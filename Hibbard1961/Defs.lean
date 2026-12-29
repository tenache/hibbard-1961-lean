module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.SetTheory.Cardinal.Finite

/-! # Definitions, as in `Challenge.lean` -/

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

end Hibbard1961
