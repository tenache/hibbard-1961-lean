module

public import Hibbard1961.Lower

/-! # The theorems of `Challenge.lean`, proved -/

public section

namespace Hibbard1961

variable {Q I O : Type*} (M : Machine Q I O)

/-- **Lemma 1.** In a distinguished machine with `n` states, the partition `P_k` has
at least `k + 1` classes, for `1 ≤ k < n`. -/
theorem lemma1 [Fintype Q] (hM : M.Distinguished) (k : ℕ) (_hk : 1 ≤ k)
    (hkn : k < Fintype.card Q) :
    k + 1 ≤ Nat.card (Quotient (M.equivAt k)) :=
  classes_ge M hM k hkn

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
      ∀ i, ∀ p ∈ A i, ∀ q ∈ A i, M.outs p J = M.outs q J → M.run p J = M.run q J :=
  family_general M hM A hne hdisj hk hrk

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
      ∀ i, ∀ p ∈ A i, ∀ q ∈ A i, M.outs p J = M.outs q J → M.run p J = M.run q J :=
  family_indep M hM hI A hne hdisj hk hrk

/-- **Theorem 1, existence.** Every set of `k > 1` states of a distinguished
machine with `n` states has a uniform experiment of length at
most `(2n - k)(k - 1)/2`.
The machine may have infinitely many inputs or outputs. -/
theorem theorem1_exists [Fintype Q] (hM : M.Distinguished)
    (A : Finset Q) (hA : 1 < A.card) :
    ∃ J : Q → List I, M.IsUniformExperiment A J ∧
      Machine.expLength A J ≤
        (2 * Fintype.card Q - A.card) * (A.card - 1) / 2 :=
  exists_general M hM A hA

/-- **Theorem 1, experiments.** For `1 < k ≤ n`, the largest length of a minimal
experiment, over all distinguished machines with `n` states
and all sets of `k` states, is `(2n - k)(k - 1)/2`. -/
theorem theorem1_experiment (n k : ℕ) (hk : 1 < k) (hkn : k ≤ n) :
    IsGreatest {l | ∃ (I O : Type) (_ : Finite I) (_ : Finite O)
        (M : Machine (Fin n) I O) (A : Finset (Fin n)),
        M.Distinguished ∧ A.card = k ∧ M.IsMinimalLength A l}
      ((2 * n - k) * (k - 1) / 2) :=
  greatest_general n k hk hkn

/-- **Theorem 1, uniform experiments.** For `1 < k ≤ n`, the largest length of a minimal
uniform experiment, over all distinguished machines with `n` states
and all sets of `k` states, is `(2n - k)(k - 1)/2`. -/
theorem theorem1_uniform (n k : ℕ) (hk : 1 < k) (hkn : k ≤ n) :
    IsGreatest {l | ∃ (I O : Type) (_ : Finite I) (_ : Finite O)
        (M : Machine (Fin n) I O) (A : Finset (Fin n)),
        M.Distinguished ∧ A.card = k ∧ M.IsMinimalUniformLength A l}
      ((2 * n - k) * (k - 1) / 2) :=
  greatest_general_uniform n k hk hkn

/-- The remark after Theorem 1: for the machine `S` and its first `k` states, any
assignment of tapes with property (i) alone has a tape of length at least
`(2n - k)(k - 1)/2`, whether or not it satisfies (ii) and (iii). -/
theorem machineS_condition_i (n k : ℕ) (hk : 1 < k) (hkn : k ≤ n)
    (J : Fin n → List (Fin (n - 1)))
    (hJ : (machineS n).CondI (Finset.univ.filter fun s => s.val < k) J) :
    (2 * n - k) * (k - 1) / 2 ≤
      Machine.expLength (Finset.univ.filter fun s : Fin n => s.val < k) J :=
  condI_lower n k hk hkn J hJ

/-- **Theorem 2, existence.** Every set of `k > 1` states of a distinguished
input-independent machine with `n` states has a uniform experiment of length at
most `(2n - k)(k - 1)/2 - (k - 2)`.
The machine may have infinitely many inputs or outputs. -/
theorem theorem2_exists [Fintype Q] (hM : M.Distinguished) (hI : M.InputIndependent)
    (A : Finset Q) (hA : 1 < A.card) :
    ∃ J : Q → List I, M.IsUniformExperiment A J ∧
      Machine.expLength A J ≤
        (2 * Fintype.card Q - A.card) * (A.card - 1) / 2 - (A.card - 2) :=
  exists_indep M hM hI A hA

/-- **Theorem 2, experiments.** For `1 < k ≤ n`, the largest length of a minimal
experiment, over all distinguished input-independent machines with `n` states
and all sets of `k` states, is `(2n - k)(k - 1)/2 - (k - 2)`. -/
theorem theorem2_experiment (n k : ℕ) (hk : 1 < k) (hkn : k ≤ n) :
    IsGreatest {l | ∃ (I O : Type) (_ : Finite I) (_ : Finite O)
        (M : Machine (Fin n) I O) (A : Finset (Fin n)),
        M.Distinguished ∧ M.InputIndependent ∧ A.card = k ∧ M.IsMinimalLength A l}
      ((2 * n - k) * (k - 1) / 2 - (k - 2)) :=
  greatest_indep n k hk hkn

/-- **Theorem 2, uniform experiments.** For `1 < k ≤ n`, the largest length of a minimal
uniform experiment, over all distinguished input-independent machines with `n` states
and all sets of `k` states, is `(2n - k)(k - 1)/2 - (k - 2)`. -/
theorem theorem2_uniform (n k : ℕ) (hk : 1 < k) (hkn : k ≤ n) :
    IsGreatest {l | ∃ (I O : Type) (_ : Finite I) (_ : Finite O)
        (M : Machine (Fin n) I O) (A : Finset (Fin n)),
        M.Distinguished ∧ M.InputIndependent ∧ A.card = k ∧ M.IsMinimalUniformLength A l}
      ((2 * n - k) * (k - 1) / 2 - (k - 2)) :=
  greatest_indep_uniform n k hk hkn

end Hibbard1961
