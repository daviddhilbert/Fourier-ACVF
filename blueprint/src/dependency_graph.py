# Adapted from daviddhilbert/special-transformations (MIT), via the ACVF-QE, Fubini-theorems and
# diamond-integral blueprints; see blueprint/README.md.
"""Render a clickable dependency graph for local file previews."""

from textwrap import fill

from plasTeX.PackageResource import PackagePreCleanupCB


def render_graph(document):
    graph = document.userdata["dep_graph"]["graphs"][document]
    dot = graph.to_dot(document.userdata["dep_graph"]["shapes"]).tred()
    dot.graph_attr.update(bgcolor="white", pad="0.2")
    dot.node_attr.update(fontname="sans-serif", fontsize="10")
    for node in graph.nodes:
        title = node.attributes["title"].textContent
        label = fill(f"{node.caption} {title}", width=30)
        dot.get_node(node.id).attr.update(label=label, URL=str(node.url))

    output = "dependency-graph.svg"
    dot.write("dependency-graph.dot")
    dot.draw(output, prog="dot")
    return [output, "dependency-graph.dot"]


def ProcessOptions(options, document):
    data = document.userdata["dep_graph"]
    data.setdefault("shapes", {"definition": "box"}).update(
        notation="box", convention="box", question="ellipse", questionC="ellipse"
    )
    document.addPackageResource(PackagePreCleanupCB(data=render_graph))
