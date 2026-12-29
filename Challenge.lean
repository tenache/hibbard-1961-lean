module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Hibbard's 1961 bounds on terminal state experiments

Thomas N. Hibbard, *Least upper bounds on minimal terminal state experiments for
two classes of sequential machines*, Journal of the ACM 8 (1961), 601-612.

A machine with `n` states is in an unknown state of a known set of `k` states. An
experiment applies inputs and observes outputs until the present state is known.
Machines are assumed distinguished: any two states can be told apart by their outputs.
The paper finds the largest length that a shortest experiment can need, for all
machines (Theorem 1) and for machines whose output depends only on the state
(Theorem 2), and shows that the value is the same when the whole input sequence
must be fixed in advance (a uniform experiment).

Karatsuba (1960) obtained the result of Theorem 2 for experiments first; the paper
says so in its footnotes 2 and 5.
-/

@[expose] public section

namespace Hibbard1961

/-! ## Machines and tapes (Section I) -/

/-- A complete sequential machine with states `Q`, inputs `I` and outputs `O`. -/
structure Machine (Q I O : Type*) where
  /-- The next state function `δ`. -/
  next : Q → I → Q
  /-- The output function `λ`. -/
  out : Q → I → O

namespace Machine

variable {Q I O : Type*} (M : Machine Q I O)

/-- `δ(q, J)`: the state reached from `q` after the tape `J`. -/
def run (q : Q) : List I → Q
  | [] => q
  | a :: J => run (M.next q a) J

/-- `λ(q, J)`: the sequence of outputs given from `q` during the tape `J`. -/
def outs (q : Q) : List I → List O
  | [] => []
  | a :: J => M.out q a :: outs (M.next q a) J

/-- Any two distinct states give different outputs on some tape. -/
def Distinguished : Prop :=
  ∀ p q : Q, p ≠ q → ∃ J : List I, M.outs p J ≠ M.outs q J

/-- The output depends on the state only, not on the input. -/
def InputIndependent : Prop :=
  ∀ (p : Q) (a b : I), M.out p a = M.out p b

/-- The partition `P_k`, as an equivalence relation: `p` and `q` are in the same
class when they give the same outputs on every tape of length `k`. -/
def equivAt (k : ℕ) : Setoid Q where
  r p q := ∀ J : List I, J.length = k → M.outs p J = M.outs q J
  iseqv := ⟨fun _ _ _ => rfl, fun h J hJ => (h J hJ).symm,
    fun h h' J hJ => (h J hJ).trans (h' J hJ)⟩

/-! ## Experiments (Section I) -/

/-- Condition (i) in the definition of an experiment for `A`, where `J p` is the
tape assigned to the state `p`: the observed outputs determine the final state. -/
def CondI (A : Finset Q) (J : Q → List I) : Prop :=
  ∀ p ∈ A, ∀ q ∈ A, M.outs p (J p) = M.outs q (J p) → M.run p (J p) = M.run q (J p)

/-- `{J p | p ∈ A}` is an experiment for `A`: conditions (i), (ii) and (iii) of
the paper. The initial part `J_i` of a tape `J` is `J.take i`. -/
structure IsExperiment (A : Finset Q) (J : Q → List I) : Prop where
  /-- (i) The observed outputs determine the final state. -/
  condI : M.CondI A J
  /-- (ii) The first input is the same for all states. -/
  condII : ∀ p ∈ A, ∀ q ∈ A, (J p).take 1 = (J q).take 1
  /-- (iii) As long as inputs and outputs agree, the next input is the same. -/
  condIII : ∀ p ∈ A, ∀ q ∈ A, ∀ i, 1 ≤ i → i < (J p).length →
    (J p).take i = (J q).take i →
    M.outs p ((J p).take i) = M.outs q ((J q).take i) →
    (J p).take (i + 1) = (J q).take (i + 1)

/-- A uniform experiment: the same tape is used for every state of `A`. -/
def IsUniformExperiment (A : Finset Q) (J : Q → List I) : Prop :=
  M.IsExperiment A J ∧ ∀ p ∈ A, ∀ q ∈ A, J p = J q

/-- The length of an experiment: the length of its longest tape. -/
def expLength (A : Finset Q) (J : Q → List I) : ℕ :=
  A.sup fun p => (J p).length

/-- `e` is the length `e(S, A)` of a minimal experiment for `A`. -/
def IsMinimalLength (A : Finset Q) (e : ℕ) : Prop :=
  IsLeast {l | ∃ J : Q → List I, M.IsExperiment A J ∧ expLength A J = l} e

/-- `u` is the length `u(S, A)` of a minimal uniform experiment for `A`. -/
def IsMinimalUniformLength (A : Finset Q) (u : ℕ) : Prop :=
  IsLeast {l | ∃ J : Q → List I, M.IsUniformExperiment A J ∧ expLength A J = l} u

end Machine

/-! ## The machine of the proof of Theorem 1 -/

/-- The machine `S` in the proof of Theorem 1, with states and inputs numbered
from 0. For `a + 2 < n` the input `a` exchanges the states `a + 1` and `a + 2` and
fixes the others. The last input, `n - 2`, fixes every state. The output is `true`
only for the last state under the last input. -/
def machineS (n : ℕ) : Machine (Fin n) (Fin (n - 1)) Bool where
  next s a :=
    if h : a.val + 2 < n then
      if s.val = a.val + 1 then ⟨a.val + 2, h⟩
      else if s.val = a.val + 2 then ⟨a.val + 1, Nat.lt_of_succ_lt h⟩
      else s
    else s
  out s a := decide (s.val + 1 = n ∧ a.val + 2 = n)

/-! ## The results -/

variable {Q I O : Type*} (M : Machine Q I O)

/-- **Lemma 1.** In a distinguished machine with `n` states, the partition `P_k` has
at least `k + 1` classes, for `1 ≤ k < n`. -/
theorem lemma1 [Fintype Q] (hM : M.Distinguished) (k : ℕ) (_hk : 1 ≤ k)
    (hkn : k < Fintype.card Q) :
    k + 1 ≤ Nat.card (Quotient (M.equivAt k)) := by
  sorry

/-- **Lemma 4.** Let `A 1, …, A r` be non-empty, pairwise disjoint sets of states of a
distinguished machine with `n` states, with `k > r` states in all. Some tape of
length at most `∑ i`, for `i` from `n - k + r` to `n - 1`, determines the final state
of any two states of the same set that give the same outputs. -/
theorem lemma4 [Fintype Q] [DecidableEq Q] (hM : M.Distinguished) {r k : ℕ}
    (A : Fin r → Finset Q) (hne : ∀ i, (A i).Nonempty)
    (hdisj : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hk : (Finset.univ.biUnion A).card = k) (hrk : r < k) :
    ∃ J : List I,
      J.length ≤ ∑ i ∈ Finset.Ico (Fintype.card Q - k + r) (Fintype.card Q), i ∧
      ∀ i, ∀ p ∈ A i, ∀ q ∈ A i, M.outs p J = M.outs q J → M.run p J = M.run q J := by
  sorry

/-- **Lemma 5.** For input-independent machines the bound of Lemma 4 can be lowered by
`k - r - 1`. -/
theorem lemma5 [Fintype Q] [DecidableEq Q] (hM : M.Distinguished)
    (hI : M.InputIndependent) {r k : ℕ}
    (A : Fin r → Finset Q) (hne : ∀ i, (A i).Nonempty)
    (hdisj : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hk : (Finset.univ.biUnion A).card = k) (hrk : r < k) :
    ∃ J : List I,
      J.length ≤ ∑ i ∈ Finset.Ico (Fintype.card Q - k + r) (Fintype.card Q), i
        - (k - r - 1) ∧
      ∀ i, ∀ p ∈ A i, ∀ q ∈ A i, M.outs p J = M.outs q J → M.run p J = M.run q J := by
  sorry

/-- **Theorem 1, existence.** Every set of `k > 1` states of a distinguished
machine with `n` states has a uniform experiment of length at
most `(2n - k)(k - 1)/2`.
The machine may have infinitely many inputs or outputs. -/
theorem theorem1_exists [Fintype Q] (hM : M.Distinguished)
    (A : Finset Q) (hA : 1 < A.card) :
    ∃ J : Q → List I, M.IsUniformExperiment A J ∧
      Machine.expLength A J ≤
        (2 * Fintype.card Q - A.card) * (A.card - 1) / 2 := by
  sorry

/-- **Theorem 1, experiments.** For `1 < k ≤ n`, the largest length of a minimal
experiment, over all distinguished machines with `n` states
and all sets of `k` states, is `(2n - k)(k - 1)/2`. -/
theorem theorem1_experiment (n k : ℕ) (hk : 1 < k) (hkn : k ≤ n) :
    IsGreatest {l | ∃ (I O : Type) (_ : Finite I) (_ : Finite O)
        (M : Machine (Fin n) I O) (A : Finset (Fin n)),
        M.Distinguished ∧ A.card = k ∧ M.IsMinimalLength A l}
      ((2 * n - k) * (k - 1) / 2) := by
  sorry

/-- **Theorem 1, uniform experiments.** For `1 < k ≤ n`, the largest length of a minimal
uniform experiment, over all distinguished machines with `n` states
and all sets of `k` states, is `(2n - k)(k - 1)/2`. -/
theorem theorem1_uniform (n k : ℕ) (hk : 1 < k) (hkn : k ≤ n) :
    IsGreatest {l | ∃ (I O : Type) (_ : Finite I) (_ : Finite O)
        (M : Machine (Fin n) I O) (A : Finset (Fin n)),
        M.Distinguished ∧ A.card = k ∧ M.IsMinimalUniformLength A l}
      ((2 * n - k) * (k - 1) / 2) := by
  sorry

/-- The remark after Theorem 1: for the machine `S` and its first `k` states, any
assignment of tapes with property (i) alone has a tape of length at least
`(2n - k)(k - 1)/2`, whether or not it satisfies (ii) and (iii). -/
theorem machineS_condition_i (n k : ℕ) (hk : 1 < k) (hkn : k ≤ n)
    (J : Fin n → List (Fin (n - 1)))
    (hJ : (machineS n).CondI (Finset.univ.filter fun s => s.val < k) J) :
    (2 * n - k) * (k - 1) / 2 ≤
      Machine.expLength (Finset.univ.filter fun s : Fin n => s.val < k) J := by
  sorry

/-- **Theorem 2, existence.** Every set of `k > 1` states of a distinguished
input-independent machine with `n` states has a uniform experiment of length at
most `(2n - k)(k - 1)/2 - (k - 2)`.
The machine may have infinitely many inputs or outputs. -/
theorem theorem2_exists [Fintype Q] (hM : M.Distinguished) (hI : M.InputIndependent)
    (A : Finset Q) (hA : 1 < A.card) :
    ∃ J : Q → List I, M.IsUniformExperiment A J ∧
      Machine.expLength A J ≤
        (2 * Fintype.card Q - A.card) * (A.card - 1) / 2 - (A.card - 2) := by
  sorry

/-- **Theorem 2, experiments.** For `1 < k ≤ n`, the largest length of a minimal
experiment, over all distinguished input-independent machines with `n` states
and all sets of `k` states, is `(2n - k)(k - 1)/2 - (k - 2)`. -/
theorem theorem2_experiment (n k : ℕ) (hk : 1 < k) (hkn : k ≤ n) :
    IsGreatest {l | ∃ (I O : Type) (_ : Finite I) (_ : Finite O)
        (M : Machine (Fin n) I O) (A : Finset (Fin n)),
        M.Distinguished ∧ M.InputIndependent ∧ A.card = k ∧ M.IsMinimalLength A l}
      ((2 * n - k) * (k - 1) / 2 - (k - 2)) := by
  sorry

/-- **Theorem 2, uniform experiments.** For `1 < k ≤ n`, the largest length of a minimal
uniform experiment, over all distinguished input-independent machines with `n` states
and all sets of `k` states, is `(2n - k)(k - 1)/2 - (k - 2)`. -/
theorem theorem2_uniform (n k : ℕ) (hk : 1 < k) (hkn : k ≤ n) :
    IsGreatest {l | ∃ (I O : Type) (_ : Finite I) (_ : Finite O)
        (M : Machine (Fin n) I O) (A : Finset (Fin n)),
        M.Distinguished ∧ M.InputIndependent ∧ A.card = k ∧ M.IsMinimalUniformLength A l}
      ((2 * n - k) * (k - 1) / 2 - (k - 2)) := by
  sorry

end Hibbard1961
