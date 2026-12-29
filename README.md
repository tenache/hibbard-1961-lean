# Hibbard 1961 in Lean

A Lean 4 formalization of

> Thomas N. Hibbard, *Least Upper Bounds on Minimal Terminal State Experiments for
> Two Classes of Sequential Machines*, Journal of the ACM 8(4), 1961, 601-612.
> [doi:10.1145/321088.321098](https://doi.org/10.1145/321088.321098)

A machine has `n` states, and its present state is known only to lie in a set of `k`
states. An *experiment* applies inputs and observes outputs until the present state is
known. In a *uniform* experiment, now usually called a homing sequence, all the inputs
are chosen in advance. The paper finds the largest length that a shortest experiment
can need. Machines are assumed *distinguished*: any two states give different outputs
on some sequence of inputs.

## What is proved

- **Theorem 1** (`theorem1_experiment`, `theorem1_uniform`). For `1 < k ≤ n` the
  largest length is `(2n - k)(k - 1)/2`, for experiments and for uniform experiments
  alike. For `k = n` it is `n(n - 1)/2`.
- **Theorem 2** (`theorem2_experiment`, `theorem2_uniform`). If the output depends only
  on the state, and not on the input, the largest length is
  `(2n - k)(k - 1)/2 - (k - 2)`, again for both kinds of experiment.
- **Existence** (`theorem1_exists`, `theorem2_exists`). Every such machine has a uniform
  experiment within these bounds, even with infinitely many inputs or outputs.
- **Lemma 1** (`lemma1`), on the number of classes of the partition `P_k`, which the
  paper quotes from Ginsburg (1958), and **Lemmas 4 and 5** (`lemma4`, `lemma5`), the
  upper bounds for families of disjoint sets.
- **The remark after Theorem 1** (`machineS_condition_i`): for the paper's machine `S`,
  condition (i) of the definition of an experiment is enough to force the length.

## Earlier work

- Moore (1956) posed the problem and proved the upper bound `n(n - 1)/2` for
  experiments on machines whose output depends only on the state. The paper notes,
  citing Mealy (1955), that this carries over to all machines with minor changes.
- Ginsburg (1958) introduced the uniform problem.
- Karatsuba (1960) was the first to obtain Theorem 2 for experiments that are not
  uniform. The paper says so in footnotes 2 and 5. It adds that his proofs carry over to
  general machines with minor changes, but do not apply to uniform experiments.

## Differences from the paper

The statements follow the paper. The proofs use its strategy and its machines, with
some steps done differently; `formalization.yaml` lists them. Two small points in the
paper are handled there as well:

- For `n = 2`, the machine `T` of the proof of Theorem 2 has no inputs. Here `T` has,
  for every `n`, one more input, which leaves every state fixed.
- In Lemma 3, the induction is announced for `i < n(S)` but used for `i = n(S)`.

Lemma 2 is proved only for disjoint families, which is all the proofs need. Lemma 3 is
replaced by a different counting argument. Neither is stated here as in the paper.

Not formalized: the example on page 604, and the exercise on page 609 about adding an
input to the machine `S`.

The statements are in `Challenge.lean`, the proofs in `Solution.lean` and
`Hibbard1961/`. `scripts/brute_force.py` checks the paper's formulas for small machines
without Lean.

## How it was made

Statements and proofs were written by Claude Opus 5.6 (Anthropic), directed by
Thomas Nathaniel Hibbard, the author's son.

In memory of Thomas N. Hibbard (1929-2016).
