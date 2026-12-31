# Switch distances and the first disconnected layer in integer boxes

Start with [the paper](Theorem.md), [the independent statement](Challenge.lean) and [the target list](comparator.json).

Five targets in Lean 4.37.1 cover universal isometry in finite and mixed boxes, the first disconnected layer of finite boxes, four consequences and the correction to the six-label example in Section 5. All minima concern the full discrepancy over all degree vectors. The layer number is half this discrepancy.

## What the comparison establishes

* [finite_isometry](IsoFinite.lean) characterizes the boxes with finite upper bounds in which the unrestricted distance is attained inside the box for every equal-degree pair. This is equivalent to connectivity of every nonempty fibre and to two structural tests, both at the original widths and at the widths capped at two. The common distance is the number of residual red copies minus the largest number of nonempty cyclically alternating closed trails partitioning all residual copies.
* [mixed_isometry](IsoMixed.lean) allows finite and infinite upper bounds in the same box. It gives the same criterion for preservation of distances. The connectivity equivalence is restricted to finite boxes.
* [first_disconnection](BoxFinal.lean) fixes nonnegative lower multiplicities and finite widths on the unordered pairs of any finite labelled vertex set. For every budget k, a pair with equal degrees but in different switch components and with full discrepancy at most k exists exactly when one of the two obstructions has length at most k. These are a simple even cycle of length at least six without an odd-distance chord, or two odd closed trails meeting only at their root with no support edge between their other vertices. The latter use the widths truncated at two. The budget formulation includes the case where both families are empty.
* [layer_consequences](BoxFinal.lean) gives the criterion for connectivity of all fibres, the lower bound six and evenness for a finite first budget, invariance under truncation and the one-way implication under widening on unchanged support.
* [figure_one](BoxRepair.lean) gives a legal three-step path for the two states drawn in [Ogawa, Hara and Takemura, Figure 1](https://www.ism.ac.jp/editsec/aism/pdf/10463_2012_Article_367.pdf#page=5), then gives disconnected states on the same host after changing the common edges. Number the vertices clockwise from the top. The printed common edges are 26 and 35. Delete 16 and 45, adding 15 and 46. Next replace 15 and 26 with 12 and 56. Finally replace 23 and 46 with 26 and 34. The alternative common edges form the full triangle 13, 15, 35. The correction concerns the illustrated binary instance only. The transcription from the drawing is an input to the theorem. The formal statement lists all edges explicitly.

The finite budget ranges over endpoint discrepancies. It does not count switches. The comparison excludes the polynomial ideal translation, complexity results for specified endpoints, signed orderings, fibre enumeration, counting theorems and a classification of all minimum witnesses.

## Proof and sources

[BoxLift](BoxLift.lean) and [BoxDistance](BoxDistance.lean) relate endpoint discrepancies to sums of residual multiplicities after removal of lower bounds and common copies. [BoxExtract](BoxExtract.lean) extracts an alternating closed walk. The two-step degree invariant follows the approach of [finishChain in Signed Switch Choices](https://github.com/Ranbaixin/signed-switch-choices/blob/44628daabf2d4ae7679f77f2c47c0891dacd2199/TraceCounterExtract.lean). Here two separate permutations track multiplicities in the remaining colour classes. No part of the earlier project is needed at build time.

[IsoCancel](IsoCancel.lean) and [IsoPathParts](IsoPathParts.lean) handle common copies and the lower bound along a path. [IsoAssemble](IsoAssemble.lean) combines the paths for alternating trails. [IsoNoGain](IsoNoGain.lean) and [IsoRestore](IsoRestore.lean) explain why the first switch on a cycle without the required chord cannot attain the unrestricted bound. [IsoLimits](IsoLimits.lean) handles finite witnesses and unbounded coordinates.

[BoxClassify](BoxClassify.lean) separates a minimal failure into the simple and repeated-label cases. [BoxHole](BoxHole.lean) and [BoxSeparated](BoxSeparated.lean) construct failures in the reverse direction. See [BoxWidths](BoxWidths.lean) for the effect of truncation. The paper credits the connectivity criterion in our companion work on degree-preserving switches. Part I, Lemma 2 of our manuscript on counting edge doublings already gives the same minimum in residual coordinates. This package presents a single formal treatment of that formula.

## Reproduction

From a clean extraction with Lean 4.37.1, Lake and the standard library, run the following commands.

~~~text
lake build Solution
lake build Challenge
python -I -B evidence/Example.py
~~~

Only Challenge.lean contains the five intentional proof holes for independent comparison. The solution is independent of that file. The Python 3.11 script enumerates the small examples and checks the explicit moves. Compare its output with [Example.json](evidence/Example.json). This enumeration checks the transcribed graphs and every three-edge fibre on the same host.

The [audit summary](evidence/verification.json) records checks on a fresh extraction. Lake's pure comparison, Lean's default kernel and con-ron were run separately from the ordinary build. Only propext, Quot.sound and Classical.choice are allowed. The [comparison transcript](evidence/compare.txt) abbreviates the local solution path. Original hashes refer to the unmodified logs.

## Attribution

OpenAI Codex GPT-6 and native subagents carried out the derivations, implementation, literature research, drafting and automated reviews. No human verification or peer review is claimed. Priority has not been established. See [AUTHORS.md](AUTHORS.md) and [the MIT license](LICENSE).
