// A faster drop-in for makefun-diff 1.0.0.
//
// run(input) returns make.fun's own patch of { old, new } as one JSON
// string, byte-identical to makefun-diff 1.0.0, by the rule the bounty
// states: lines cut after every \n, the common prefix kept, then the
// common suffix of what is left, Myers's greedy search between them
// (the deletion wins a tie, no move past either text's end, every run
// of equal lines followed as far as it goes, the first path to both
// ends is the script), and the same hunk layout. The speed comes from
// interning every line to a small integer once per case, so the hot
// loop compares ints and never strings, and from running the search
// over flat Int32Array V rows, one per edit count, instead of
// allocating a path object per step. Nothing is kept from one case to
// the next: every run() call builds its own table and rows.

/** Op kinds, as numbers so the backtrack can push them cheaply. */
const KEEP = 0;
const DEL = 1;
const INS = 2;

/** Kept lines shown before and after each change run in a hunk. */
const CONTEXT = 3;

/** A diagonal no path reached at some edit count. */
const UNREACHABLE = -2;

/** A text's lines, each with its "\n" (the last one without, when the text does not end in one). */
function tokenize(text) {
  const lines = [];
  let start = 0;
  for (;;) {
    const at = text.indexOf('\n', start);
    if (at === -1) break;
    lines.push(text.slice(start, at + 1));
    start = at + 1;
  }
  if (start < text.length) lines.push(text.slice(start));
  return lines;
}

/** The lines' integer ids, one per line; the table is shared between the two texts so equal lines share an id. */
function intern(lines, table) {
  const ids = new Int32Array(lines.length);
  for (let i = 0; i < lines.length; i++) {
    const line = lines[i];
    let id = table.get(line);
    if (id === undefined) {
      id = table.size;
      table.set(line, id);
    }
    ids[i] = id;
  }
  return ids;
}

/**
 * The edit script's runs over two id arrays, [{ kind, count }] in order.
 * The forward search keeps one V row per edit count d: row d holds, for
 * each diagonal k from -d to d, the furthest old line a path of d edits
 * reaches on k, at index k + d, or UNREACHABLE where no path reached.
 * The backtrack then replays the same choices from those rows.
 */
function middleRuns(a, b) {
  const n = a.length;
  const m = b.length;
  const rows = [];
  const first = new Int32Array(1);
  {
    // The d = 0 snake from the first lines: follow every run of equal lines.
    let x0 = -1;
    let y0 = -1;
    while (x0 + 1 < n && y0 + 1 < m && a[x0 + 1] === b[y0 + 1]) {
      x0++;
      y0++;
    }
    first[0] = x0;
  }
  rows.push(first);
  let dEnd = 0;
  let kEnd = 0;
  let found = first[0] === n - 1 && first[0] === m - 1;
  if (!found) {
    for (let d = 1; d <= n + m; d++) {
      const row = new Int32Array(2 * d + 1);
      const prev = rows[d - 1];
      let ri = 0;
      for (let k = -d; k <= d; k += 2, ri += 2) {
        // The deletion's candidate from diagonal k - 1, the insertion's
        // from k + 1, at d - 1: a move past the end of either text is no
        // candidate, and the deletion wins when both reach one point.
        let del = UNREACHABLE;
        let ins = UNREACHABLE;
        if (k > -d) {
          const v = prev[ri - 2];
          if (v !== UNREACHABLE && v + 1 < n) del = v + 1;
        }
        if (k < d) {
          const v = prev[ri];
          if (v !== UNREACHABLE && v - k < m) ins = v;
        }
        if (del === UNREACHABLE && ins === UNREACHABLE) {
          row[ri] = UNREACHABLE;
          continue;
        }
        // The snake from the chosen move: follow every run of equal lines.
        let x = del >= ins ? del : ins;
        let y = x - k;
        while (x + 1 < n && y + 1 < m && a[x + 1] === b[y + 1]) {
          x++;
          y++;
        }
        row[ri] = x;
        if (x === n - 1 && y === m - 1) {
          dEnd = d;
          kEnd = k;
          found = true;
          rows.push(row);
          break;
        }
      }
      if (found) break;
      rows.push(row);
    }
  }
  if (!found) throw new Error('diff: the search ended without reaching both ends');

  // Backtrack the first path to both ends, collecting its runs in reverse.
  const rev = [];
  const pushRev = (kind) => {
    const last = rev[rev.length - 1];
    if (last !== undefined && last.kind === kind) last.count++;
    else rev.push({ kind, count: 1 });
  };
  let k = kEnd;
  let x = rows[dEnd][k + dEnd];
  for (let d = dEnd; d >= 1; d--) {
    const prev = rows[d - 1];
    // The same two candidates the forward search weighed at (d, k).
    let del = UNREACHABLE;
    let ins = UNREACHABLE;
    if (k > -d) {
      const v = prev[k + d - 2];
      if (v !== UNREACHABLE && v + 1 < n) del = v + 1;
    }
    if (k < d) {
      const v = prev[k + d];
      if (v !== UNREACHABLE && v - k < m) ins = v;
    }
    if (del === UNREACHABLE && ins === UNREACHABLE) {
      throw new Error('diff: the backtrack lost the path');
    }
    if (del >= ins) {
      // A deletion: old line xPre goes, then the snake's kept lines.
      const xPre = del;
      const from = k + d - 2;
      for (let t = x; t > xPre; t--) pushRev(KEEP);
      pushRev(DEL);
      x = prev[from];
      k = k - 1;
    } else {
      // An insertion: new line xPre - k goes, then the snake's kept lines.
      const xPre = ins;
      const from = k + d;
      for (let t = x; t > xPre; t--) pushRev(KEEP);
      pushRev(INS);
      x = prev[from];
      k = k + 1;
    }
  }
  // The d = 0 snake: the kept lines from the start.
  for (let t = x; t >= 0; t--) pushRev(KEEP);
  return rev.reverse();
}

/** make.fun's own patch of input.old into input.new, as one JSON string. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const aLines = tokenize(input.old);
  const bLines = tokenize(input.new);
  const n = aLines.length;
  const m = bLines.length;
  const table = new Map();
  const aIds = intern(aLines, table);
  const bIds = intern(bLines, table);
  // The common prefix, then the common suffix of what is left.
  let prefix = 0;
  while (prefix < n && prefix < m && aIds[prefix] === bIds[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && aIds[n - 1 - suffix] === bIds[m - 1 - suffix]) suffix++;
  const midRuns = middleRuns(aIds.subarray(prefix, n - suffix), bIds.subarray(prefix, m - suffix));

  // The runs over the whole texts.
  const runs = [];
  if (prefix > 0) runs.push({ kind: KEEP, count: prefix });
  for (const r of midRuns) runs.push(r);
  if (suffix > 0) runs.push({ kind: KEEP, count: suffix });

  // The change runs: each a stretch of deletions and insertions between two kept lines.
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (const r of runs) {
    if (r.kind === KEEP) {
      o += r.count;
      p += r.count;
      continue;
    }
    let c = changes[changes.length - 1];
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (r.kind === DEL) {
      c.dels += r.count;
      o += r.count;
      deleted += r.count;
    } else {
      c.ins += r.count;
      p += r.count;
      inserted += r.count;
    }
  }

  // The hunks: change runs at most 2 * CONTEXT kept lines apart share one.
  const hunks = [];
  for (const c of changes) {
    const h = hunks[hunks.length - 1];
    const prev = h === undefined ? undefined : h[h.length - 1];
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }

  const out = [`makefun-diff/1 old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  // A line as the patch writes it: its op, the line, a newline, and "%" on
  // a line of its own when it had none. Only a text's last line can lack a
  // newline, so the check rides on the index, not on every line.
  const put = (op, line, last) => {
    out.push(op, line);
    if (last && !line.endsWith('\n')) out.push('\n%\n');
  };
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) put('=', aLines[at], at === n - 1);
      for (let i = 0; i < c.dels; i++) put('-', aLines[c.o + i], c.o + i === n - 1);
      for (let i = 0; i < c.ins; i++) put('+', bLines[c.p + i], c.p + i === m - 1);
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) put('=', aLines[at], at === n - 1);
  }
  return out.join('');
}
