"""Discovery tool (NOT part of any proof): summarize a loc8 run (JSON-lines file of subtrees).
Reports totals, leaf types, the subtree-size distribution, the heaviest subtrees with the
sup-distance of their root box to the nearest labeled MS acceptance centre, and the share of nodes
in near-field (root within 0.05 of an MS centre) versus far-field subtrees.

usage: python3 -I loc8_summary.py run.jsonl [consts=probe_data/loc8_consts.txt] [pre=N]
"""
import sys, json
import numpy as np

fn = sys.argv[1]; consts = 'probe_data/loc8_consts.txt'; pre = 0
for a in sys.argv[2:]:
    if a.startswith('consts='): consts = a[7:]
    if a.startswith('pre='): pre = int(a[4:])
C = {}
for ln in open(consts):
    t = ln.split(); C[t[0]] = np.array([float(x) for x in t[2:]])
cens = [(C['ACC%d' % i][:16] + C['ACC%d' % i][16:32]) / 2 for i in range(int(C['NACC'][0]))]
R = [json.loads(l) for l in open(fn)]
tot = {k: sum(r.get(k, 0) for r in R) for k in ['nodes', 'W', 'E', 'G', 'Q', 'N', 'A', 'open', 'capped']}
print('subtrees %d  nodes %d (+pre %d = %d)  leaves W %d E %d G %d Q %d N %d A %d  capped %d open %d' %
      (len(R), tot['nodes'], pre, tot['nodes'] + pre, tot['W'], tot['E'], tot['G'], tot['Q'], tot['N'], tot['A'], tot['capped'], tot['open']))
n = np.array([r['nodes'] for r in R]); s = np.sort(n)[::-1]
print('subtree sizes: median %d, p90 %d, max %d; top 1%% of subtrees hold %.1f%% of nodes, top 10 hold %.1f%%' %
      (np.median(n), np.percentile(n, 90), n.max(), 100 * s[:max(1, len(s) // 100)].sum() / s.sum(), 100 * s[:10].sum() / s.sum()))
print('cpu seconds total %.0f' % sum(r['sec'] for r in R))


def dist(r):
    lo = np.array(r['lo']); hi = np.array(r['hi'])
    return min(np.maximum(0, np.maximum(lo - c, c - hi)).max() for c in cens)


near = [r for r in R if dist(r) <= 0.05]
print('near-field subtrees (root within sup-distance 0.05 of an MS centre): %d holding %d nodes (%.1f%%)' %
      (len(near), sum(r['nodes'] for r in near), 100 * sum(r['nodes'] for r in near) / max(1, tot['nodes'])))
print('heaviest subtrees: (index, nodes, capped, maxdepth, sec, root sup-distance to MS, median root width)')
for r in sorted(R, key=lambda r: -r['nodes'])[:15]:
    w = np.array(r['hi']) - np.array(r['lo'])
    print('  %4d %9d %d %3d %8.0f  %.3f  %.3f' % (r['i'], r['nodes'], r['capped'], r['maxd'], r['sec'], dist(r), np.median(w)))
