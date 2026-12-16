// /tools/: computational tools.
import { page } from "../frame.mjs";
import { effortTable, TOOLS } from "../efforts.mjs";

page("/tools/", {
  title: "Computational tools",
  description:
    "Programs that compute Ext groups, spectral sequences and homotopy groups: what they compute, how far they " +
    "got, where they are, which atlas values came from them.",
  body:
    `<h1>Computational tools</h1><p class="lede">Much of what is known about the stems was computed by machine: ` +
    "minimal resolutions and Ext groups, Adams differentials, effective homology. These are the programs, what " +
    "they reached, where to find them, and which items of the atlas rest on them. A value computed by a program " +
    "enters the atlas only through the publication that reports it.</p>\n" +
    `${effortTable(TOOLS, true)}`,
});
