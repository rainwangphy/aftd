// The status page: reads the file the scheduler lane pushes every few minutes
// (aftd/status.py) and draws a light per lane. Nothing is sent anywhere.
(function () {
  const box = document.getElementById("st");
  if (!box) return;
  const src = box.dataset.src;
  const STALE = 30 * 60; // seconds without an update before the lights go grey
  const esc = (t) => String(t).replace(/[&<>"]/g, (c) => ({"&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;"}[c]));
  const ago = (s) => s < 90 ? "just now" : s < 5400 ? Math.round(s / 60) + " min ago" : Math.round(s / 3600) + " h ago";
  const WORD = {working: "working", waiting: "waiting", stopped: "stopped", off: "off", unknown: "no news"};
  const TODAY = [
    ["proved", "statements proved"], ["stated", "new statements in Lean"],
    ["problems", "open problems read from papers"], ["results", "paper results read"],
    ["handed_up", "handed up to the frontier agent"], ["closed", "closed by it"],
    ["inbox_waiting", "waiting in its inbox"]];

  function draw(d) {
    const now = Date.now() / 1000, age = now - d.generated, stale = age > STALE;
    document.getElementById("st-upd").innerHTML = stale
      ? `<strong>No update for ${ago(age).replace(" ago", "")}</strong>: the lights show the last known state.`
      : `Updated ${ago(age)} &middot; times are ${esc(d.timezone)}`;
    document.getElementById("st-lanes").innerHTML = d.lanes.map((l) => {
      const st = stale ? "unknown" : l.state;
      const last = l.last && !stale ? ` <span class="small">&middot; last step ${ago(now - l.last)}</span>` : "";
      return `<article class="card st-lane st-${st}">
        <h3><i class="dot ${st}"></i>${esc(l.name)} <span class="st-word">${WORD[st] || st}</span></h3>
        <p class="st-doing">${esc(l.doing)}${last}</p>
        <p class="small">${esc(l.role)}</p></article>`;
    }).join("");
    document.getElementById("st-today").innerHTML = TODAY.map(([k, label]) =>
      `<div class="st-num"><span class="st-v">${(d.today[k] ?? 0).toLocaleString()}</span>
       <span class="small">${label}</span></div>`).join("");
    document.getElementById("st-sched").innerHTML = d.schedule.map((x) =>
      `<li class="st-${x.state}"><span class="st-at">${esc(x.at)}</span> ${esc(x.what)}
       <span class="st-chip">${x.state === "running" ? "now" : x.state}</span></li>`).join("");
  }

  function load() {
    fetch(src + "?t=" + Math.floor(Date.now() / 60000), {cache: "no-store"})
      .then((r) => (r.ok ? r.json() : Promise.reject(r.status)))
      .then(draw)
      .catch(() => {
        document.getElementById("st-upd").textContent = "The status file could not be read just now; trying again shortly.";
      });
  }
  load();
  setInterval(load, 3 * 60 * 1000);
})();
