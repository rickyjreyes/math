"""Layered dependency-graph drawing used for theorem and Lean-declaration maps.

Nodes are placed at explicit layout coordinates (1 layout unit = ``unit``
inches), boxes are sized to their measured text, and the figure size is set
from the resulting extent, so every graph is reproducible and legible at
print size.  Only dependencies stated in the manuscripts are drawn.
"""
from __future__ import annotations

from matplotlib.patches import FancyBboxPatch, FancyArrowPatch

from .style import OI


def _rad(opts, p0, p1, default):
    """arc3 radius; with opts['bulge'] the arc's sideways excursion is fixed in layout units
    (apex offset = rad * chord / 2), so long and short arcs stay in the same margin."""
    if "bulge" not in opts:
        return opts.get("rad", default)
    chord = max(1e-9, ((p1[0] - p0[0]) ** 2 + (p1[1] - p0[1]) ** 2) ** 0.5)
    return opts.get("sign", 1) * 2 * opts["bulge"] / chord


def draw_dag(ax, nodes, edges, *, fontsize=6.6, unit=0.5, min_w=1.2, min_h=0.5,
             edge_color="#555555", edge_lw=0.7, rad=0.0, margin=0.15, extra=None):
    """nodes: {key: dict(xy=(x, y), label=str, fc, ec, lw, ls, fs, w, h)}
    edges: iterable of (src, dst) or (src, dst, dict(color, ls, lw, rad, start, end)).
    extra: optional list of (x0, x1, y0, y1) regions that must stay inside the figure."""
    fig = ax.figure
    ax.set_position([0, 0, 1, 1])
    ax.set_axis_off()
    renderer = fig.canvas.get_renderer()
    geom = {}
    for k, n in nodes.items():
        x, y = n["xy"]
        t = ax.text(x, y, n["label"], ha="center", va="center", fontsize=n.get("fs", fontsize),
                    zorder=4, color=n.get("tc", OI["black"]), linespacing=1.15,
                    family=n.get("family", None))
        ext = t.get_window_extent(renderer)
        w_in, h_in = ext.width / fig.dpi, ext.height / fig.dpi
        w = max(n.get("w", min_w), w_in / unit + 0.28)
        h = max(n.get("h", min_h), h_in / unit + 0.22)
        geom[k] = (x, y, w, h)
    x0 = min(g[0] - g[2] / 2 for g in geom.values()) - margin
    x1 = max(g[0] + g[2] / 2 for g in geom.values()) + margin
    y0 = min(g[1] - g[3] / 2 for g in geom.values()) - margin
    y1 = max(g[1] + g[3] / 2 for g in geom.values()) + margin
    for e in edges:   # keep left-margin arcs inside the figure
        o = e[2] if len(e) > 2 else {}
        if o.get("src_side") == "left" and o.get("dst_side") == "left":
            xs, ys = geom[e[0]][0] - geom[e[0]][2] / 2, geom[e[0]][1]
            yt = geom[e[1]][1]
            x0 = min(x0, xs - o.get("bulge", 0.25 * abs(o.get("rad", 0.5)) * abs(ys - yt)) - margin)
    for (a, b, c, d) in (extra or []):
        x0, x1, y0, y1 = min(x0, a), max(x1, b), min(y0, c), max(y1, d)
    fig.set_size_inches((x1 - x0) * unit, (y1 - y0) * unit)
    ax.set_xlim(x0, x1)
    ax.set_ylim(y0, y1)
    for k, n in nodes.items():
        x, y, w, h = geom[k]
        ax.add_patch(FancyBboxPatch((x - w / 2, y - h / 2), w, h,
                                    boxstyle="round,pad=0.02,rounding_size=0.1",
                                    fc=n.get("fc", "white"), ec=n.get("ec", OI["black"]),
                                    lw=n.get("lw", 0.7), ls=n.get("ls", "-"), zorder=3))

    def anchor(k, toward):
        x, y, w, h = geom[k]
        tx, ty = toward
        dx, dy = tx - x, ty - y
        if abs(dx) * h > abs(dy) * w:   # exit through left/right side
            return (x + (w / 2) * (1 if dx > 0 else -1), y)
        return (x, y + (h / 2) * (1 if dy > 0 else -1))

    def side(k, where):
        x, y, w, h = geom[k]
        return {"left": (x - w / 2, y), "right": (x + w / 2, y),
                "top": (x, y + h / 2), "bottom": (x, y - h / 2)}[where]

    for e in edges:
        s, t = e[0], e[1]
        opts = e[2] if len(e) > 2 else {}
        p0 = opts.get("start") or (side(s, opts["src_side"]) if "src_side" in opts else anchor(s, geom[t][:2]))
        p1 = opts.get("end") or (side(t, opts["dst_side"]) if "dst_side" in opts else anchor(t, geom[s][:2]))
        ax.add_patch(FancyArrowPatch(p0, p1, arrowstyle="-|>", mutation_scale=7,
                                     lw=opts.get("lw", edge_lw), color=opts.get("color", edge_color),
                                     ls=opts.get("ls", "-"),
                                     connectionstyle=f"arc3,rad={_rad(opts, p0, p1, rad)}",
                                     shrinkA=1.5, shrinkB=1.5, zorder=2))
    return geom


def legend_boxes(ax, items, loc="lower left", **kw):
    from matplotlib.patches import Patch
    handles = [Patch(fc=fc, ec=ec, lw=0.7, label=lab, ls=ls) for lab, fc, ec, ls in items]
    ax.legend(handles=handles, loc=loc, fontsize=6.5, frameon=False, **kw)


def lean_map(ax, groups, edges, *, col_gap=3.2, row_gap=0.78, fontsize=6.2, unit=0.5,
             header_fc="#FFF3DC", header_ec=OI["orange"], decl_fc="white", decl_ec=OI["blue"],
             cross_color="#9A9A9A", columns=None, reduce=False):
    """Draw manuscript statements (column headers) above the Lean declarations cited for them.

    groups: list of (header_text, [declaration short names]).
    edges:  (u, v) pairs meaning the Lean body of v mentions u.
    columns: optional list giving each group's column index (groups sharing a column stack).
    Declarations inside a group are ordered so that in-group edges point downward.
    reduce: draw the transitive reduction (same reachability, fewer arrows).  The drawn
    edges are stored as ax.drawn_edges."""
    import networkx as nx
    if reduce:
        g = nx.DiGraph(list(edges))
        if nx.is_directed_acyclic_graph(g):
            edges = list(nx.transitive_reduction(g).edges())
    edges = sorted(edges, key=lambda e: (str(e[0]), str(e[1])))   # deterministic drawing order
    nodes, col_of = {}, {}
    cols = columns or list(range(len(groups)))
    ycursor = {}
    for gi, (head, decls) in enumerate(groups):
        c = cols[gi]
        x = c * col_gap
        y0 = ycursor.get(c, 0.0)
        nodes[f"H{gi}"] = dict(xy=(x, y0), label=head, fc=header_fc, ec=header_ec, lw=0.9, fs=fontsize + 0.3)
        sub = nx.DiGraph()
        sub.add_nodes_from(decls)
        sub.add_edges_from((u, v) for (u, v) in edges if u in decls and v in decls)
        order = list(nx.lexicographical_topological_sort(sub, key=decls.index))
        for j, d in enumerate(order):
            nodes[d] = dict(xy=(x, y0 - (j + 1.15) * row_gap), label=d,
                            fc=decl_fc, ec=decl_ec, fs=fontsize,
                            family="DejaVu Sans Mono" if d.isascii() else "DejaVu Sans")
            col_of[d] = c
        ycursor[c] = y0 - (len(order) + 1.15) * row_gap - 0.55
    E = []
    for (u, v) in edges:
        if u in nodes and v in nodes:
            cu, cv = col_of.get(u), col_of.get(v)
            dy = nodes[v]["xy"][1] - nodes[u]["xy"][1]
            if cu == cv and dy < 0 and abs(dy) < row_gap * 1.5:
                opts = dict(src_side="bottom", dst_side="top")
            elif cu == cv:
                # arc along the left margin; arc3 with rad<0 bulges left when travelling down
                opts = dict(src_side="left", dst_side="left", sign=(1 if dy < 0 else -1),
                            bulge=0.18 + 0.045 * abs(dy) / row_gap)
            elif cv > cu:
                opts = dict(src_side="right", dst_side="left", color=cross_color, rad=0.08)
            else:
                opts = dict(src_side="left", dst_side="right", color=cross_color, rad=-0.08)
            E.append((u, v, opts))
    ax.drawn_edges = [(u, v) for (u, v, _) in E]
    # header-to-group bracket lines (thin, no arrow)
    geom = draw_dag(ax, nodes, E, fontsize=fontsize, unit=unit, min_w=2.6, min_h=0.42)
    for gi, (head, decls) in enumerate(groups):
        hx, hy, hw, hh = geom[f"H{gi}"]
        last = min(decls, key=lambda d: geom[d][1])
        lx, ly, lw_, lh = geom[last]
        xb = hx - max(geom[d][2] for d in decls) / 2 - 0.12
        ax.plot([xb, xb], [hy - hh / 2 - 0.05, ly], color=header_ec, lw=0.8, zorder=1)
    return geom
