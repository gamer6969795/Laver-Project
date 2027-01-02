{
const h = location.hostname, own = h.endsWith('.github.io') && location.pathname.split('/')[1];
const REPO = own ? h.split('.')[0] + '/' + own : 'gamer6969795/Laver-Project', GH = 'https://github.com/' + REPO;
const $ = s => document.querySelector(s), $$ = s => [...document.querySelectorAll(s)];
const esc = s => String(s ?? '').replace(/[&<>"']/g, c => '&#' + c.charCodeAt() + ';');
$$('[data-gh]').forEach(a => a.href = GH + a.dataset.gh);

/* ---------- Laver tables ---------- */
const memo = {};
function table(n) {                       // rows of A_n, one period each; N stands for 0
  if (memo[n]) return memo[n];
  const N = 1 << n, r = Array(N + 1); r[N] = Array.from({length: N}, (_, i) => i + 1);
  for (let a = N - 1; a; a--) { const c = [a + 1]; while (c[c.length - 1] !== N) { const q = r[c[c.length - 1]]; c.push(q[a % q.length]); } r[a] = c; }
  return memo[n] = r;
}
const at = (r, a, b) => r[a][(b - 1) % r[a].length];

/* ---------- the opening chapters ---------- */
const SC = [
 {k:'Idea', t:'Can a table of 1 + 1 hide a number this big?', b:`<p>A Laver table is a multiplication table on 1, 2, …, 2ⁿ. Two rules fill it in: a∗1 = a+1, and a∗(b∗c) = (a∗b)∗(a∗c). The last number counts as 0.</p><p>Every row repeats. As the tables double in size, the first row's period goes 1, 1, 2, 4, 4, 8, 8, 8, 8, 16 and then stays at 16 for as far as anyone can compute.</p><p><strong>q(5) is the first table where that period becomes 32. Nobody has proved in ordinary mathematics (ZFC) that it exists.</strong></p>`, n:8, cap:'The Laver table A₈', s:'All 65,536 entries. Lighter means larger.'},
 {k:'Laver', t:'It began with very large infinities', b:`<p>Richard Laver found these tables around 1990 while studying maps from a level of the set-theoretic universe into itself. Such maps can be applied to each other, and that operation obeys the same rule.</p><p>If those maps exist, the first-row period grows past every bound, so q(5) exists. Randall Dougherty then showed it must be enormous.</p><p><strong>The tables are finite, but the only known reasons for q(5) are infinite.</strong></p>`, n:4, num:1, hi:[1], cap:'A₄, with row 1 marked', s:'It repeats 2, 12, 14, 0.'},
 {k:'Period', t:'The first row, table by table', b:`<p>In A₅, row 1 reads 2, 12, 14, 16, 18, 28, 30, 0 and then starts over. Those eight steps are its period.</p><p>Period 16 arrives in A₉. The next change is q(5). If it exists, it comes far beyond anything a computer could reach.</p><p><strong>So the question can't be settled by looking. It needs a proof.</strong></p>`, strip:1, cap:'First rows of A₀ to A₁₂', s:'Bright squares are zeros.'},
 {k:'Ladder', t:'Four events, one after another', b:`<p>Before row 1 reaches period 32, row 11 must do the same. Before that, row 13 must reach period 2¹⁷. Before that, one short product, called d₆₄, must turn nonzero.</p><p>So each event is known to follow from the next one up.</p><p><strong>Can anyone climb the other way? There are nine small steps from row 11 to row 1. Prove them all, and q(5) has a new way in.</strong></p>`, n:5, num:1, hi:[1,11,13], col:16, cap:'A₅ with rows 1, 11 and 13', s:'Column 16 still reads 0 in rows 1 and 11.'},
 {k:'Lean', t:'A computer checks every result', b:`<p>Each task here is one fixed statement in Lean, a language for checking proofs. You or your AI assistant write a proof and send it in.</p><p>Lean checks that it proves exactly that statement. If it does, the board updates and you get the points. If a statement is false, disproving it scores the same.</p><p><strong>Nobody has to be persuaded, and nobody has to review your proof.</strong></p>`, n:6, cap:'The Laver table A₆', s:'The same rules, 4,096 entries.'},
 {k:'Map', t:'Where a group can help', b:`<p><strong>Build the basics.</strong> Short Lean proofs about the tables. Start here.</p><p><strong>Find the same fact in other rows.</strong> Many small, separate records.</p><p><strong>Climb the ladder.</strong> Real open problems, best attacked by splitting them into smaller ones.</p><p><a href="#map">Open the research map</a></p>`, n:7, cap:'The Laver table A₇', s:'16,384 entries.'},
];
// Photos for the chapters. pos sets which part stays in view. Sources and licences are in img/README.md.
const PHOTOS = {
  Idea: {f: 'slide-rule', pos: '100% 50%', cap: 'A “computer” with a slide rule, 1951', s: 'NACA Lewis laboratory · NASA, public domain'},
  Laver: {f: 'algebra', pos: '62% 50%', cap: 'Trying out “Monroe Methods for Algebra”, 1951', s: 'NACA Langley laboratory · NASA, public domain'},
  Period: {f: 'readings', pos: '48% 50%', cap: 'Copying readings row by row, 1949', s: 'NACA Lewis laboratory · NASA, public domain'},
  Ladder: {f: 'desks', pos: '100% 50%', cap: 'The Computer Department at work, 1949', s: 'NACA High-Speed Flight Research Station · NASA, no known copyright restrictions'},
  Lean: {f: 'telereader', pos: '55% 50%', cap: 'A machine takes over the readings, 1952', s: 'NACA Lewis laboratory · NASA, public domain'},
  Map: {f: 'office', pos: '45% 50%', cap: 'The Computer Section, 1957', s: 'NACA Lewis laboratory · NASA, public domain'},
};
let cur = 0;
function draw() {
  const c = $('#pic'), s = SC[cur], W = c.clientWidth, H = c.clientHeight, d = Math.min(devicePixelRatio || 1, 2); if (!W) return;
  c.width = W * d; c.height = H * d; const x = c.getContext('2d'); x.scale(d, d);
  const mix = v => { const A = [18, 58, 46], B = [96, 132, 92], C = [238, 205, 146], [p, q, u] = v < .5 ? [A, B, v * 2] : [B, C, v * 2 - 1]; return p.map((e, i) => Math.round(e + (q[i] - e) * u)); };
  if (s.strip) {
    const rows = 13, g = Math.max(22, H / 15), n0 = 20, w = W * .7 / n0, x0 = W - n0 * w, y0 = (H - rows * g) / 2;
    x.font = '600 14px Inter,sans-serif'; x.textAlign = 'right'; x.textBaseline = 'middle';
    for (let n = 0; n < rows; n++) { const r = table(n), N = 1 << n, P = r[1].length;
      for (let b = 1; b <= n0; b++) { const z = at(r, 1, b) === N; x.fillStyle = z ? '#f1d49b' : `rgb(${mix(.1 + .4 * ((b - 1) % P) / P)})`; x.fillRect(x0 + (b - 1) * w + 1, y0 + n * g + 3, w - 2, g - 6); }
      x.fillStyle = '#f4efdf'; x.fillText('period ' + P, x0 - 12, y0 + n * g + g / 2); }
    return;
  }
  const r = table(s.n), N = 1 << s.n, S = Math.max(H, W * .8), k = S / N, X = W - S, Y = s.num ? 0 : (H - S) / 2;
  if (s.num) {
    x.textAlign = 'center'; x.textBaseline = 'middle'; x.font = `600 ${Math.max(9, Math.min(k * .42, 22))}px Inter,sans-serif`;
    for (let a = 1; a <= N; a++) for (let b = 1; b <= N; b++) { const v = at(r, a, b), z = v === N, on = s.hi.includes(a), t = z ? 0 : v / N; let q = mix(.05 + .55 * t); if (on) q = mix(.72 + .28 * t); if (b === s.col && on) q = [197, 86, 47];
      const px = X + (b - 1) * k, py = Y + (a - 1) * k; x.fillStyle = `rgb(${q})`; x.fillRect(px + .5, py + .5, k - 1, k - 1); x.fillStyle = on ? (b === s.col ? '#fff' : '#17301f') : '#ffffff99'; if (k > 17) x.fillText(z ? 0 : v, px + k / 2, py + k / 2 + 1); }
    return;
  }
  const o = document.createElement('canvas'); o.width = o.height = N; const ox = o.getContext('2d'), im = ox.createImageData(N, N);
  for (let a = 1; a <= N; a++) for (let b = 1; b <= N; b++) { const v = at(r, a, b), q = mix(v === N ? 0 : v / N), i = 4 * ((a - 1) * N + b - 1); im.data.set([...q, 255], i); }
  ox.putImageData(im, 0, 0); x.imageSmoothingEnabled = false; x.drawImage(o, X, Y, S, S);
}
function scene(i) { cur = Math.max(0, Math.min(SC.length - 1, i)); const s = SC[cur]; $('#scene').innerHTML = `<h2>${s.t}</h2>${s.b}`; const p = PHOTOS[s.k], im = $('#photo'); $('.hero').classList.toggle('ph', !!p); im.hidden = !p; $('#pic').hidden = !!p; if (p) { im.src = `img/${p.f}.jpg`; im.alt = p.cap; im.style.objectPosition = p.pos; } $('#capT').textContent = (p || s).cap; $('#capS').textContent = (p || s).s;
  $$('#chap button').forEach((b, j) => b.setAttribute('aria-pressed', j === cur)); $('#prev').disabled = !cur; $('#next').disabled = cur === SC.length - 1; draw(); }
$('#chap').innerHTML = SC.map((s, i) => `<button data-i="${i}"><i>0${i + 1}</i>${s.k}</button>`).join('');
$('#chap').onclick = e => { const b = e.target.closest('button'); if (b) scene(+b.dataset.i); };
$('#prev').onclick = () => scene(cur - 1); $('#next').onclick = () => scene(cur + 1);
const heroSize = new ResizeObserver(draw); heroSize.observe($('#pic')); scene(0);

/* ---------- fixed content ---------- */
const HZ = 'https://github.com/hzyhhzy/laver-table-results/blob/main/';
const ROUTES = {basics:'Build the basics', ladder:'The ladder, going down', climb:'The ladder, going up', question:'The big questions'};
const KNOWN = [
 ['The order of events', 'If q(5) exists, then d₆₄ < q₁₃(17) < q₁₁(5) < q(5), where q_a(k) is the first table in which row a has period 2ᵏ.', 'Lean', HZ + 'two-superhuge/README.md'],
 ['Three more periods come free', 'If q(5) = s, then q(6) = 2s−1, q(7) = 4s−3 and q(8) = 8s−7.', 'Lean', HZ + 'three-huge-boundary/doubling/README.md'],
 ['A large cardinal is enough', 'An almost 3-huge cardinal gives q(5).', 'Lean', HZ + 'three-huge-boundary/ALMOST.md'],
 ['There is no short proof', 'If q(5) exists, any proof of it from ZFC, even with a proper class of super-2-huge cardinals, costs more than f_ε₀(2²⁰⁴⁶) in the stated proof system.', 'Lean', HZ + 'two-superhuge/README.md'],
 ['Row 5 says the same as row 1', '5∗8 is zero in exactly the tables where 1∗16 is zero.', 'Paper proof', HZ + 'busy-beaver/q5-27/proof.md'],
 ['“Every period appears” is a statement about axioms', 'Over Peano arithmetic it is equivalent to the Σ₁ soundness of strong set theories, such as ZFC with an n-huge cardinal for each fixed n. If that is right, ZFC cannot prove it unless ZFC is inconsistent, so it is not a task here.', 'Preprint, not peer reviewed', 'https://github.com/Rogerhu12/math-preprints/tree/main/laver-tables'],
];
$('#knownList').innerHTML = KNOWN.map(k => `<div class="know"><h3>${k[0]}</h3><p>${k[1]}</p><p><a href="${k[3]}">${k[2]} ↗</a></p></div>`).join('');
$('#prompt').textContent = `Help me contribute to the q(5) desk: ${GH}

1. Clone the repository and read README.md, lean/Laver/Table.lean, lean/Laver/Targets.lean, lean/Laver/Lemmas.lean, lean/Laver/Action.lean and data/tasks.json.
2. Suggest an open task that suits us. The open tasks under "Build the basics" are the quickest. Read the accepted proofs in lean/Laver/Proofs for examples. Tell me your choice before going on.
3. Write one Lean file with the theorem name README.md gives for that kind of result. Use only the imports it allows. Don't use sorry, axioms or native_decide.
4. Check it with: python3 tools/judge.py local prove TARGET FILE
5. When it prints ACCEPTED, show me the file. If I agree, open an issue titled "[proof] TARGET" using the Submit a proof form.
6. Read the verdict on the issue. If Lean says no, fix the file and edit the same issue.

If the statement looks false, try to disprove it: that scores the same. If you get stuck, tell me plainly what failed.`;

/* ---------- data ---------- */
let D = {tasks: [], records: [], splits: []}, claims = {}, live = [], state = 'loading';
const done = t => t.status !== 'open', tid = t => 't-' + t.id.replace(/\./g, '-');
const when = d => new Date(d.length === 10 ? d + 'T12:00' : d).toLocaleDateString(undefined, {day: 'numeric', month: 'short', year: 'numeric'});
const user = u => `<a href="https://github.com/${encodeURIComponent(u)}">@${esc(u)}</a>`;
const results = () => [...D.tasks.filter(done).map(t => ({...t.verdict, points: t.points, what: `${t.id} ${t.status}`, title: t.title})), ...D.records.map(r => ({...r, what: 'Same-row record', title: r.target})), ...D.splits.map(s => ({...s, what: 'Split', title: s.target}))].sort((a, b) => b.issue - a.issue);
const badge = t => done(t) ? `<span class="tag done">${t.status === 'proved' ? 'Proved' : 'Disproved'}</span>` : claims[t.target] ? `<span class="tag open">Being worked on</span>` : `<span class="tag">Open</span>`;
const issueURL = (kind, target) => `${GH}/issues/new?template=proof.yml&title=${encodeURIComponent('[proof] ' + target)}&target=${encodeURIComponent(target)}&kind=${encodeURIComponent(kind)}`;

function home() {
  const n = D.tasks.length, d = D.tasks.filter(done).length, R = results(), P = {};
  $('#nOpen').textContent = n - d; $('#nDone').textContent = d; $('#nClaim').textContent = state === 'live' ? Object.keys(claims).length : '–'; $('#qOpen').textContent = `Choose from ${n - d}`;
  R.forEach(r => { const p = P[r.by] ??= {pts: 0, k: 0, last: ''}; p.pts += r.points; p.k++; if (r.date > p.last) p.last = r.date; });
  const L = Object.entries(P).sort((a, b) => b[1].pts - a[1].pts || a[1].last.localeCompare(b[1].last));
  $('#lb').innerHTML = L.map(([u, p], i) => `<li><span class="n">${i + 1}</span><span class="av">${esc(u[0].toUpperCase())}</span><span>${user(u)}<small>Last result ${when(p.last)}</small></span><span class="p">+${p.pts}<small>${p.k} accepted</small></span></li>`).join('') || '<li class="empty">No accepted results yet. The first proof takes first place.</li>';
  $('#nextN').textContent = 'Next # ' + (L.length + 1); $('#barU').style.width = 100 * d / (n || 1) + '%'; $('#barN').textContent = `${d} / ${n}`;
  $('#four').innerHTML = [[n, 'Published statements', '#tasks'], [d, 'Settled by Lean', '#log'], [D.records.length, 'Same-row records', '#rows'], [D.splits.length, 'Approved splits', '#log']].map(x => `<a href="${x[2]}"><b>${x[0]}</b>${x[1]}</a>`).join('');
  $('#latest').innerHTML = R[0] ? `<b>Latest verdict</b> ${esc(R[0].title)} <span class="tag done">Accepted</span>` : '<b>Latest verdict</b> Nothing yet';
}

/* ---------- pages ---------- */
const F = {q: '', route: '', level: '', status: 'open'};
const PAGES = {
  tasks() {
    const sel = (id, label, o) => `<label>${label}<select id="${id}">${o.map(([v, t]) => `<option value="${v}"${F[id] === v ? ' selected' : ''}>${t}</option>`).join('')}</select></label>`;
    $('#page').innerHTML = `<div class="head"><div><h1>Tasks</h1><p>Each task is one frozen Lean statement. Prove it, disprove it, or split it.</p></div><span id="count" class="tag"></span></div><div class="filters"><label>Search tasks<input id="q" type="search" placeholder="ID, keyword or Lean name" value="${esc(F.q)}"></label>${sel('route', 'Route', [['', 'All routes'], ...Object.entries(ROUTES)])}${sel('level', 'Level', [['', 'All levels'], ...['Starter', 'Standard', 'Hard', 'Open step', 'Open problem'].map(x => [x, x])])}${sel('status', 'Status', [['', 'All'], ['open', 'Open'], ['done', 'Settled']])}</div><div class="list" id="list"></div>`;
    const show = () => { const L = D.tasks.filter(t => (!F.route || t.route === F.route) && (!F.level || t.level === F.level) && (!F.status || (F.status === 'done') === done(t)) && (t.id + t.target + t.title + t.say).toLowerCase().includes(F.q.toLowerCase()));
      $('#count').textContent = L.length + (L.length === 1 ? ' task' : ' tasks');
      $('#list').innerHTML = L.map(t => `<a href="#${tid(t)}"><span><code>${esc(t.id)} · ${esc(t.target)}</code><b>${esc(t.title)}</b><span class="meta"><span class="tag ${t.level.split(' ')[0]}">${t.level}</span>${ROUTES[t.route]}</span></span><span>${badge(t)}</span><span>${t.points} pts</span></a>`).join('') || `<p style="padding:18px;margin:0">${state === 'loading' ? 'Loading the tasks…' : 'No task matches. Try clearing a filter.'}</p>`; };
    ['q', 'route', 'level', 'status'].forEach(k => $('#' + k).oninput = e => { F[k] = e.target.value; show(); }); show();
  },
  map() {
    const T = Object.fromEntries(D.tasks.map(t => [t.id, t])), bx = (x, y, w, t, s, c, href) => `${href ? `<a href="${href}">` : ''}<rect x="${x}" y="${y}" width="${w}" height="58" rx="7" fill="${c}" stroke="var(--rule)"/><text class="t" x="${x + w / 2}" y="${y + 25}" text-anchor="middle">${t}</text><text class="m" x="${x + w / 2}" y="${y + 45}" text-anchor="middle">${s}</text>${href ? '</a>' : ''}`;
    const part = i => D.tasks.filter(t => t.id.length === 3 && t.id.startsWith(i)), U1 = part('U1'), col = i => (part(i).length && part(i).every(t => t.status === 'proved')) ? 'var(--green)' : 'var(--brown)';
    const steps = [['q(5) exists', 'row 1, period 32', 'Q2', 'L1', 'U1'], ['Row 11 event', '11∗16 nonzero', '', 'L2', 'U2'], ['Row 13 event', 'period 2¹⁷', '', 'L3', 'U3'], ['d₆₄ event', '(((13∗14)∗12)∗7)∗64 nonzero', 'Q1']];
    $('#page').innerHTML = `<h1>Research map</h1><p>An arrow means “if this happens, so does that”. Solid arrows are known, and the three marked L1 to L3 are proved here in Lean. Dashed arrows are open.</p><div class="scroll"><svg viewBox="0 112 1000 508" role="img" aria-label="Implications between the events on the ladder"><defs><marker id="ar" viewBox="0 0 8 8" refX="7" refY="4" markerWidth="8" markerHeight="8" orient="auto-start-reverse"><path d="M0 0L8 4L0 8z" fill="context-stroke"/></marker></defs>
    ${steps.map((s, i) => bx(370, 130 + i * 140, 260, s[0], s[1], 'var(--card)', s[2] ? '#t-' + s[2] : '')).join('')}
    ${steps.slice(0, 3).map((s, i) => { const y = 190 + i * 140; return `<path d="M450 ${y}V${y + 76}" stroke="var(--link)" stroke-width="2.5" marker-end="url(#ar)"/><a href="#t-${s[3]}"><text x="436" y="${y + 43}" text-anchor="end">${s[3]} · ${T[s[3]] && T[s[3]].status === 'proved' ? 'proved' : 'known'}</text></a><path d="M550 ${y + 78}V${y + 2}" stroke="${col(s[4])}" stroke-width="2.5" stroke-dasharray="7 6" marker-end="url(#ar)"/><a href="#t-${s[4]}a"><text x="564" y="${y + 43}">${s[4]} · ${part(s[4]).length} steps</text></a>`; }).join('')}
    ${bx(20, 130, 230, 'Same fact, other rows', '2∗16, 5∗8 and more', 'var(--card)', '#rows')}<path d="M254 159H366" stroke="var(--link)" stroke-width="2.5" marker-start="url(#ar)" marker-end="url(#ar)"/>
    ${bx(750, 130, 230, 'Almost 3-huge cardinal', 'beyond ZFC', 'var(--card)', '#sources')}<path d="M746 159H634" stroke="var(--link)" stroke-width="2.5" marker-end="url(#ar)"/><text x="690" y="148" text-anchor="middle">known</text>
    ${bx(750, 270, 230, 'A simple finite claim', 'not found yet', 'var(--soft)', '#t-Q2')}<path d="M748 285L634 186" stroke="var(--brown)" stroke-width="2.5" stroke-dasharray="7 6" marker-end="url(#ar)"/>
    ${bx(20, 550, 230, 'Basics', 'needed for L1 to L3', 'var(--card)', '#t-F1')}</svg></div>
    <h2 id="steps" style="margin-top:28px">From row 11 to q(5) in nine steps</h2><p>Each step asks: if the left entry is nonzero in some table, must the right one be too? Prove all nine and row 11 forces q(5). Disprove one and it does not. The reverse of each step came out of <a href="${GH}/blob/main/search/steps.cpp">a computer search</a>, which has not been checked in Lean.</p>${U1.map(t => `<div class="row"><a href="#${tid(t)}">${esc(t.id)} ${esc(t.title)}</a>${badge(t)}</div>`).join('')}<h2 style="margin-top:28px">From d₆₄ to row 11</h2><p>U2 happens inside one row, C = 12∗11: column 4 is the row 13 event and column 16 is the row 11 event. U3 happens inside another row, B = ((13∗14)∗12)∗7, starting at column 64. <a href="${GH}/blob/main/lean/Laver/Climb.lean">Lean checks</a> that these steps give U2 and U3. It uses the entry of A₁₇ in <a href="#t-L0">L0</a>, which is now proved.</p>${[...part('U2'), ...part('U3')].map(t => `<div class="row"><a href="#${tid(t)}">${esc(t.id)} ${esc(t.title)}</a>${badge(t)}</div>`).join('')}<h2 style="margin-top:28px">How to use it</h2><p><b>A full climb to q(5) can't be a shortcut.</b> The d₆₄ event has no short ZFC proof either, so the ladder trades one hard target for a slightly easier-looking one. The gain is a simpler statement to attack.</p><p><b>To add a new idea,</b> send it as a split of Q2: prove in Lean that your finite claim gives q(5). It then becomes a task of its own once the maintainer approves it.</p><p><b>For the other side,</b> a disproof of Q1 would show that q(5) does not exist.</p>`;
  },
  rows() {
    const ok = Object.fromEntries(D.records.map(r => [r.target, r])), tabs = [7, 8, 9, 10, 11, 12].map(n => [table(n), 1 << n]); let c = 0, g = '<span></span>' + [0, 1, 2, 3, 4, 5, 6].map(t => `<b>${1 << t}</b>`).join('');
    for (let a = 2; a <= 64; a++) { g += `<span class="r">row ${a}</span>`; for (let t = 0; t < 7; t++) { const name = `SameAsQ5_${a}_${t}`, z = tabs.every(([r, N]) => at(r, a, 1 << t) === N); if (z) c++;
      g += ok[name] ? `<a class="ok" title="Proved by ${esc(ok[name].by)}" href="${GH}/issues/${+ok[name].issue}">proved</a>` : z ? `<a href="${issueURL('same as q(5)', name)}" aria-label="Submit ${name}">open</a>` : '<span class="no">no</span>'; } }
    $('#page').innerHTML = `<div class="head"><div><h1>Same-row records</h1><p>Which other entries turn nonzero in exactly the same table as 1∗16? Each one you prove is a separate record, worth 20 points and accepted automatically.</p></div><span class="tag">${D.records.length} proved · ${c} possible</span></div>
    <p>“No” means the entry is already nonzero in a table up to A₁₂, while 1∗16 is still 0 there. “Open” only means it hasn't been ruled out, and many of these may be false. Row 2, column 16 and row 5, column 8 are known on paper, so they are good first records. Both are now proved, along with rows 3 and 4. Their files show how the action law is used.</p>
    <pre>theorem Laver.Solved.SameAsQ5_5_3 : Laver.Targets.SameAsQ5 5 3 := by   -- row 5, column 2^3 = 8</pre><div class="grid">${g}</div>`;
  },
  log() {
    const R = results(); $('#page').innerHTML = `<h1>Verification log</h1><p>Accepted results are in the repository. The issue list below comes straight from GitHub.</p><h2>Accepted</h2>${R.map(r => `<div class="row"><span class="tag done">${esc(r.what)}</span><b>${esc(r.title)}</b> ${user(r.by)} <a href="${GH}/issues/${+r.issue}">#${+r.issue}</a><time>${when(r.date)}</time></div>`).join('') || '<p>No accepted results yet.</p>'}
    <h2 style="margin-top:28px">Recent issues</h2>${live.map(i => `<div class="row"><span class="tag ${i.state === 'open' ? 'open' : ''}">${i.state === 'open' ? 'Open' : 'Closed'}</span><a href="${GH}/issues/${+i.number}">${esc(i.title)}</a> ${user(i.user.login)}<time>${when(i.updated_at)}</time></div>`).join('') || `<p>${state === 'loading' ? 'Loading…' : state === 'live' ? 'No issues yet.' : `GitHub's issue list could not be loaded here. <a href="${GH}/issues">See it on GitHub</a>.`}</p>`}`;
  },
  join() {
    $('#page').innerHTML = `<h1>How to join</h1><ol class="steps"><li><h3>Pick a task</h3><p>“Build the basics” comes first, and F7 is the shortest. <a href="#rows">Same-row records</a> are separate small proofs, though many squares may turn out false. Claiming is optional, and several people may work on one task.</p></li><li><h3>Write one Lean file</h3><p>By hand or with an AI assistant. The task page shows the exact theorem to write.</p></li><li><h3>Check it yourself</h3><p>No install needed: <a href="https://codespaces.new/${REPO}">open a Codespace</a> in your browser, and put your file in the lean folder. It uses your own GitHub account's free hours. Or work on your own computer with <a href="https://github.com/leanprover/elan">Lean installed</a>:</p><pre>git clone ${GH}
cd ${REPO.split('/')[1]}
python3 tools/judge.py local prove LastRowButOne MyProof.lean</pre></li><li><h3>Send it in</h3><p>Paste it into the <a href="${GH}/issues/new?template=proof.yml">Submit a proof</a> form. The verdict appears on the issue. If Lean says no, edit the issue and it is checked again.</p></li></ol>
    <h2>What is automatic</h2><div class="know"><h3>Proofs, disproofs, same-row records</h3><p>Checked, recorded and scored with no person involved.</p><p>Automatic</p></div><div class="know"><h3>Splits</h3><p>Lean checks that your smaller claims give the task. The maintainer then decides whether they are real progress by adding one label.</p><p>One click</p></div><div class="know"><h3>Ideas and dead ends</h3><p>Lean can't check these, so they score nothing and wait for nobody. <a href="${GH}/issues/new?template=idea.yml">Post one</a>.</p><p>No review</p></div>
    <h2 style="margin-top:32px">Prompt for an AI agent</h2><pre>${esc($('#prompt').textContent)}</pre><button class="btn dark" data-copy="prompt">Copy the prompt</button>`;
  },
  sources() { $('#page').innerHTML = `<h1>Sources</h1><p>This desk builds on work by others.</p>${KNOWN.map(k => `<div class="know"><h3>${k[0]}</h3><p>${k[1]}</p><p><a href="${k[3]}">${k[2]} ↗</a></p></div>`).join('')}<div class="know"><h3>Laver Table Results</h3><p>By hzyhhzy and contributors, with most results credited there to GPT Astra. The source of the ladder, the doublings and the proof-length bound.</p><p><a href="https://github.com/hzyhhzy/laver-table-results">Repository ↗</a></p></div><div class="know"><h3>Notes on Laver Tables</h3><p>By @test_alpha0. Introduced the Basic Laver Pattern used in later lower bounds.</p><p><a href="https://arxiv.org/abs/2501.06733">arXiv ↗</a></p></div>`; },
};
function taskPage(t) {
  const N = t.needs.map(i => D.tasks.find(x => x.id === i)).filter(Boolean), kids = D.tasks.filter(x => x.from === t.target), prop = t.prop, imp = t.module === 'Laver.Targets' ? 'Laver' : t.module;
  $('#page').innerHTML = `<p><a href="#tasks">← All tasks</a></p><div class="head"><div><h1>${esc(t.title)}</h1><p class="meta"><code>${esc(t.id)} · ${esc(t.target)}</code><span class="tag ${t.level.split(' ')[0]}">${t.level}</span>${badge(t)}<span>${t.points} pts</span></p></div></div><p>${esc(t.say)}</p>
  ${done(t) ? `<p>${t.status === 'proved' ? 'Proved' : 'Disproved'} by ${user(t.verdict.by)} on ${when(t.verdict.date)}. <a href="${GH}/blob/main/${encodeURI(t.verdict.file)}">Read the proof ↗</a></p>` : ''}
  <h2>Frozen statement</h2><pre>${esc(t.lean)}</pre>${done(t) ? '' : `<h2>What to write</h2><pre>import ${esc(imp)}

-- a proof
theorem Laver.Solved.${esc(t.target)} : ${esc(prop)} := by
  …

-- or a disproof
theorem Laver.Refuted.${esc(t.target)} : ¬ ${esc(prop)} := by
  …

-- or a split into 1 to 4 smaller claims
def Laver.Premise.MyClaim : Prop := …
theorem Laver.Split.${esc(t.target)} : Laver.Premise.MyClaim → ${esc(prop)} := by
  …</pre><p class="acts"><a class="btn dark" href="${issueURL('prove', t.target)}">Submit a result</a><a class="btn plain" href="${GH}/issues/new?template=claim.yml&title=${encodeURIComponent('[claim] ' + t.target)}">Claim it</a></p>`}
  ${claims[t.target] ? `<p>Working on it: ${claims[t.target].map(user).join(', ')}</p>` : ''}${N.length ? `<h2>Helpful first</h2>${N.map(x => `<div class="row"><a href="#${tid(x)}">${esc(x.id)} ${esc(x.title)}</a>${badge(x)}</div>`).join('')}` : ''}${kids.length ? `<h2>Splits</h2>${kids.map(x => `<div class="row"><a href="#${tid(x)}">${esc(x.id)} ${esc(x.title)}</a>${badge(x)}</div>`).join('')}` : ''}`;
}
function route(scroll) {
  let k = location.hash.slice(1); if (k === 'main') return; const t = D.tasks.find(t => tid(t) === k), P = t || Object.hasOwn(PAGES, k); if (k.startsWith('t-') && !t && state === 'loading') return;
  $('#home').hidden = !!P; $('#page').hidden = $('#sub').hidden = !P; $('#menu').open = false;
  if (t) taskPage(t); else if (P) PAGES[k](); else { home(); draw(); }
  $$('#sub a').forEach(a => a.hash === '#' + (t ? 'tasks' : k) ? a.setAttribute('aria-current', 'page') : a.removeAttribute('aria-current'));
  const h1 = P && $('#page h1'); document.title = h1 ? h1.textContent + ' · The q(5) desk' : 'The q(5) desk'; if (scroll) scrollTo(0, 0);
}
addEventListener('hashchange', () => route(true));
document.addEventListener('click', async e => { const b = e.target.closest('[data-copy]'); if (!b) return; let m = 'Prompt copied'; try { await navigator.clipboard.writeText($('#' + b.dataset.copy).textContent); } catch { m = 'Copying is blocked here. Select the text instead.'; } $('#toast').textContent = m; $('#toast').className = 'on'; setTimeout(() => $('#toast').className = '', 2200); });
$('#theme').onclick = () => { const r = document.documentElement, dark = r.dataset.theme ? r.dataset.theme === 'dark' : matchMedia('(prefers-color-scheme:dark)').matches; r.dataset.theme = dark ? 'light' : 'dark'; try { localStorage.theme = r.dataset.theme; } catch {} };
try { if (localStorage.theme) document.documentElement.dataset.theme = localStorage.theme; } catch {}
const get = async u => { const r = await fetch(u, {cache: 'no-cache'}); if (!r.ok) throw r.status; return r.json(); };
(async () => {
  route();
  try { D = await get('data/tasks.json'); state = 'local'; route(); } catch {}
  // The published copy can lag behind a new verdict, so ask the repository for the newest one too.
  try { if (own) D = await get(`https://raw.githubusercontent.com/${REPO}/main/data/tasks.json`); state = 'local'; } catch {}
  try { const I = (await get(`https://api.github.com/repos/${REPO}/issues?state=all&sort=updated&per_page=100`)).filter(i => !i.pull_request); live = I.slice(0, 40);
    I.filter(i => i.state === 'open').forEach(i => { const m = /^\[(?:claim|proof)\]\s*(\w+)/.exec(i.title); if (m) { const s = claims[m[1]] ??= []; if (!s.includes(i.user.login)) s.push(i.user.login); } }); state = 'live'; } catch { if (state === 'loading') state = 'failed'; }
  if (!(document.activeElement?.closest('#page') && $('#q'))) route();
})();
}
