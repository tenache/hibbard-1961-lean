module

public import Hibbard1961.Upper
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Lower bounds and the two theorems

The paper counts the times `m(i, j)` at which the tape must advance a state `i`
through the state `j`. Here the same count is an induction on the tape: the total
distance to the last state, over the states that give an output `true`, grows by at
most one with each input.
-/

public section

namespace Hibbard1961

open Finset Machine

/-- The machine `T` in the proof of Theorem 2, with one more input, which fixes
every state. (For `n = 2` the machine in the paper has no inputs.) -/
def machineT (n : ℕ) : Machine (Fin n) (Fin (n - 1)) Bool where
  next := (machineS n).next
  out s _ := decide (s.val + 1 = n)

theorem machineT_indep (n : ℕ) : (machineT n).InputIndependent := fun _ _ _ => rfl

theorem next_val (n : ℕ) (s : Fin n) (a : Fin (n - 1)) :
    ((machineS n).next s a).val =
      if a.val + 2 < n then
        if s.val = a.val + 1 then a.val + 2 else if s.val = a.val + 2 then a.val + 1 else s.val
      else s.val := by
  simp only [machineS]
  split_ifs <;> rfl

theorem next_involutive (n : ℕ) (a : Fin (n - 1)) (s : Fin n) :
    (machineS n).next ((machineS n).next s a) a = s := by
  apply Fin.ext
  rw [next_val, next_val]
  split_ifs <;> omega

theorem next_injective (n : ℕ) (a : Fin (n - 1)) :
    Function.Injective fun s => (machineS n).next s a :=
  Function.LeftInverse.injective (g := fun s => (machineS n).next s a) (next_involutive n a)

/-- Each input permutes the states, so distinct states stay distinct. -/
theorem run_injective {n : ℕ} {M : Machine (Fin n) (Fin (n - 1)) Bool}
    (hM : M.next = (machineS n).next) (J : List (Fin (n - 1))) :
    Function.Injective fun s => M.run s J := by
  induction J with
  | nil => exact fun _ _ h => h
  | cons a J ih =>
    intro p q h
    have h' := ih h
    rw [hM] at h'
    exact next_injective n a h'

theorem distinguished_aux {n : ℕ} {M : Machine (Fin n) (Fin (n - 1)) Bool}
    (hM : M.next = (machineS n).next)
    (hout : ∀ (s : Fin n) (a : Fin (n - 1)), a.val + 2 = n →
      M.out s a = decide (s.val + 1 = n)) (d : ℕ) :
    ∀ s t : Fin n, s.val < t.val → t.val + 1 + d = n → ∃ J, M.outs s J ≠ M.outs t J := by
  induction d with
  | zero =>
    intro s t hst ht
    refine ⟨[⟨n - 2, by omega⟩], ?_⟩
    have h1 : s.val + 1 ≠ n := by omega
    have h2 : t.val + 1 = n := by omega
    simp only [outs, ne_eq, List.cons.injEq, and_true]
    rw [hout _ _ (by simp; omega), hout _ _ (by simp; omega)]
    simp [h1, h2]
  | succ d ih =>
    intro s t hst ht
    let a : Fin (n - 1) := ⟨t.val - 1, by omega⟩
    have ha : a.val = t.val - 1 := rfl
    have h1 : (M.next s a).val = s.val := by
      rw [hM, next_val, ha]
      split_ifs <;> omega
    have h2 : (M.next t a).val = t.val + 1 := by
      rw [hM, next_val, ha]
      split_ifs <;> omega
    obtain ⟨J, hJ⟩ := ih (M.next s a) (M.next t a) (by omega) (by omega)
    refine ⟨a :: J, fun h => hJ ?_⟩
    simp only [outs, List.cons.injEq] at h
    exact h.2

theorem distinguished_of {n : ℕ} {M : Machine (Fin n) (Fin (n - 1)) Bool}
    (hM : M.next = (machineS n).next)
    (hout : ∀ (s : Fin n) (a : Fin (n - 1)), a.val + 2 = n →
      M.out s a = decide (s.val + 1 = n)) : M.Distinguished := by
  intro p q hpq
  rcases lt_or_gt_of_ne (fun h => hpq (Fin.ext h) : p.val ≠ q.val) with h | h
  · exact distinguished_aux hM hout (n - (q.val + 1)) p q h (by omega)
  · obtain ⟨J, hJ⟩ := distinguished_aux hM hout (n - (p.val + 1)) q p h (by omega)
    exact ⟨J, hJ.symm⟩

theorem machineS_distinguished (n : ℕ) : (machineS n).Distinguished :=
  distinguished_of rfl fun s a ha => by simp [machineS, ha]

theorem machineT_distinguished (n : ℕ) : (machineT n).Distinguished :=
  distinguished_of rfl fun _ _ _ => rfl

/-- The states that give the output `true` at some point of the tape. -/
def seen {n : ℕ} (M : Machine (Fin n) (Fin (n - 1)) Bool) (J : List (Fin (n - 1))) :
    Finset (Fin n) := univ.filter fun s => true ∈ M.outs s J

theorem mem_seen_cons {n : ℕ} (M : Machine (Fin n) (Fin (n - 1)) Bool) (a : Fin (n - 1))
    (J : List (Fin (n - 1))) (s : Fin n) :
    s ∈ seen M (a :: J) ↔ M.out s a = true ∨ M.next s a ∈ seen M J := by
  simp only [seen, outs, mem_filter, mem_univ, true_and, List.mem_cons, eq_comm (a := true)]

/-- One input changes the total weight of a set of states by at most one. -/
theorem sum_preimage_le {n : ℕ} (w : ℕ → ℕ) (hw : ∀ i, i + 1 < n → w i ≤ w (i + 1) + 1)
    (hw' : ∀ i, w (i + 1) ≤ w i) (a : Fin (n - 1)) (D : Finset (Fin n)) :
    ∑ s ∈ univ.filter (fun s => (machineS n).next s a ∈ D), w s.val
      ≤ ∑ s ∈ D, w s.val + if a.val + 2 < n then 1 else 0 := by
  have h1 : ∑ s ∈ univ.filter (fun s => (machineS n).next s a ∈ D), w s.val
      = ∑ s ∈ D, w ((machineS n).next s a).val := by
    refine sum_bij' (fun s _ => (machineS n).next s a) (fun s _ => (machineS n).next s a)
      ?_ ?_ ?_ ?_ ?_
    · intro s hs; exact (mem_filter.1 hs).2
    · intro s hs; exact mem_filter.2 ⟨mem_univ _, by rwa [next_involutive]⟩
    · intro s _; exact next_involutive n a s
    · intro s _; exact next_involutive n a s
    · intro s _; rw [next_involutive]
  rw [h1]
  split_ifs with ha
  · -- only the state `a + 2` gains weight, and at most 1
    let t : Fin n := ⟨a.val + 2, ha⟩
    calc ∑ s ∈ D, w ((machineS n).next s a).val
        ≤ ∑ s ∈ D, (w s.val + if s = t then 1 else 0) := by
          refine sum_le_sum fun s _ => ?_
          rw [next_val, ite_eq_left ha]
          have e : s = t ↔ s.val = a.val + 2 := Fin.ext_iff
          by_cases h2 : s.val = a.val + 1
          · rw [ite_eq_left h2, h2]
            exact (hw' (a.val + 1)).trans (Nat.le_add_right _ _)
          · by_cases h3 : s.val = a.val + 2
            · rw [ite_eq_right h2, ite_eq_left h3, ite_eq_left (e.2 h3), h3]
              exact hw (a.val + 1) (by omega)
            · rw [ite_eq_right h2, ite_eq_right h3]
              exact Nat.le_add_right _ _
      _ ≤ _ := by
          rw [sum_add_distrib, sum_ite_eq']
          split_ifs <;> omega
  · refine le_of_eq ?_
    rw [Nat.add_zero]
    refine sum_congr rfl fun s _ => ?_
    rw [next_val, ite_eq_right ha]

theorem weightS {n : ℕ} (J : List (Fin (n - 1))) :
    ∑ s ∈ seen (machineS n) J, (n - s.val) ≤ J.length := by
  induction J with
  | nil => simp [seen, outs]
  | cons a J ih =>
    have hp := sum_preimage_le (n := n) (fun i => n - i) (fun i _ => by omega)
      (fun i => by omega) a (seen (machineS n) J)
    rw [List.length_cons]
    by_cases ha : a.val + 2 < n
    · have hsub : seen (machineS n) (a :: J) ⊆
          univ.filter fun s => (machineS n).next s a ∈ seen (machineS n) J := by
        intro s hs
        refine mem_filter.2 ⟨mem_univ _, ((mem_seen_cons _ _ _ _).1 hs).resolve_left ?_⟩
        simp only [machineS, decide_eq_true_eq]
        omega
      have := sum_le_sum_of_subset (f := fun s : Fin n => n - s.val) hsub
      rw [ite_eq_left ha] at hp
      omega
    · have hn : 0 < n := by have := a.2; omega
      let t : Fin n := ⟨n - 1, by omega⟩
      have hsub : seen (machineS n) (a :: J) ⊆ insert t
          (univ.filter fun s => (machineS n).next s a ∈ seen (machineS n) J) := by
        intro s hs
        rcases (mem_seen_cons _ _ _ _).1 hs with h | h
        · refine mem_insert.2 (Or.inl (Fin.ext ?_))
          simp only [machineS, decide_eq_true_eq] at h
          change s.val = n - 1
          omega
        · exact mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, h⟩)
      have h1 := sum_le_sum_of_subset (f := fun s : Fin n => n - s.val) hsub
      have h2 : ∀ B : Finset (Fin n),
          ∑ s ∈ insert t B, (n - s.val) ≤ 1 + ∑ s ∈ B, (n - s.val) := by
        intro B
        by_cases ht : t ∈ B
        · rw [insert_eq_of_mem ht]; omega
        · rw [sum_insert ht]
          have : n - t.val = 1 := by change n - (n - 1) = 1; omega
          omega
      have := h2 (univ.filter fun s => (machineS n).next s a ∈ seen (machineS n) J)
      rw [ite_eq_right ha] at hp
      omega

theorem weightT {n : ℕ} (J : List (Fin (n - 1))) (hJ : J ≠ []) :
    1 + ∑ s ∈ seen (machineT n) J, (n - 1 - s.val) ≤ J.length := by
  induction J with
  | nil => exact absurd rfl hJ
  | cons a J ih =>
    have hp := sum_preimage_le (n := n) (fun i => n - 1 - i) (fun i _ => by omega)
      (fun i => by omega) a (seen (machineT n) J)
    have hle : ∑ s ∈ seen (machineT n) (a :: J), (n - 1 - s.val) ≤
        ∑ s ∈ univ.filter (fun s => (machineS n).next s a ∈ seen (machineT n) J),
          (n - 1 - s.val) := by
      refine sum_le_sum_of_ne_zero fun s hs hne => mem_filter.2 ⟨mem_univ _, ?_⟩
      refine ((mem_seen_cons _ _ _ _).1 hs).resolve_left fun h => hne ?_
      simp only [machineT, decide_eq_true_eq] at h
      omega
    rw [List.length_cons]
    by_cases hJ' : J = []
    · subst hJ'
      have h0 : seen (machineT n) ([] : List (Fin (n - 1))) = ∅ := by simp [seen, outs]
      have h1 : univ.filter (fun s => (machineS n).next s a ∈ seen (machineT n) []) = ∅ := by
        simp [h0]
      rw [h1, sum_empty] at hle
      simp only [List.length_nil]
      omega
    · have := ih hJ'
      split_ifs at hp <;> omega

/-- The first state never moves and never gives the output `true`. -/
theorem outs_zero {n : ℕ} {M : Machine (Fin n) (Fin (n - 1)) Bool}
    (hM : M.next = (machineS n).next) (hout : ∀ s a, M.out s a = true → s.val + 1 = n)
    (z : Fin n) (hz : z.val = 0) (hn : 1 < n) (J : List (Fin (n - 1))) :
    true ∉ M.outs z J := by
  induction J with
  | nil => simp [outs]
  | cons a J ih =>
    have h1 : M.next z a = z := by
      apply Fin.ext
      rw [hM, next_val]
      split_ifs <;> omega
    intro h
    simp only [outs, h1, List.mem_cons] at h
    rcases h with h | h
    · have := hout z a h.symm
      omega
    · exact ih h

/-- Two output sequences without `true` are equal. -/
theorem outs_eq_of_not_seen {n : ℕ} (M : Machine (Fin n) (Fin (n - 1)) Bool) (p q : Fin n)
    (J : List (Fin (n - 1))) (hp : true ∉ M.outs p J) (hq : true ∉ M.outs q J) :
    M.outs p J = M.outs q J := by
  have key : ∀ l : List Bool, true ∉ l → l = List.replicate l.length false := by
    intro l hl
    refine List.eq_replicate_iff.2 ⟨rfl, fun b hb => ?_⟩
    cases b with
    | false => rfl
    | true => exact absurd hb hl
  rw [key _ hp, key _ hq, length_outs, length_outs]

/-- Under condition (i), the tape of the first state makes every other state of
`A` give the output `true`. -/
theorem subset_seen {n k : ℕ} {M : Machine (Fin n) (Fin (n - 1)) Bool}
    (hM : M.next = (machineS n).next) (hout : ∀ s a, M.out s a = true → s.val + 1 = n)
    (hk : 1 < k) (hkn : k ≤ n) (J : Fin n → List (Fin (n - 1)))
    (hJ : M.CondI (univ.filter fun s => s.val < k) J) :
    (univ.filter fun s : Fin n => 1 ≤ s.val ∧ s.val < k) ⊆
      seen M (J ⟨0, by omega⟩) := by
  intro s hs
  obtain ⟨-, h1, h2⟩ := mem_filter.1 hs
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  by_contra hno
  have hz := outs_zero hM hout ⟨0, by omega⟩ rfl (by omega) (J ⟨0, by omega⟩)
  have h := hJ ⟨0, by omega⟩ (mem_filter.2 ⟨mem_univ _, by simp only; omega⟩) s
    (mem_filter.2 ⟨mem_univ _, h2⟩) (outs_eq_of_not_seen M _ _ _ hz hno)
  have := congrArg Fin.val (run_injective hM _ h)
  simp only at this
  omega

theorem sum_fin_eq {n k : ℕ} (hkn : k ≤ n) (w : ℕ → ℕ) :
    ∑ s ∈ univ.filter (fun s : Fin n => 1 ≤ s.val ∧ s.val < k), w s.val =
      ∑ i ∈ Ico 1 k, w i := by
  refine sum_bij (fun s _ => s.val) ?_ ?_ ?_ ?_
  · intro s hs; exact mem_Ico.2 (mem_filter.1 hs).2
  · intro s _ t _ h; exact Fin.ext h
  · intro i hi
    have := mem_Ico.1 hi
    exact ⟨⟨i, by omega⟩, mem_filter.2 ⟨mem_univ _, this⟩, rfl⟩
  · intro s _; rfl

theorem sum_weight {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∑ i ∈ Ico 1 k, (n - i) = (2 * n - k) * (k - 1) / 2 := by
  rw [← sum_closed n k hk hkn]
  refine sum_bij (fun i _ => n - i) ?_ ?_ ?_ ?_
  · intro i hi; have := mem_Ico.1 hi; exact mem_Ico.2 (by omega)
  · intro i hi j hj h; have := mem_Ico.1 hi; have := mem_Ico.1 hj; omega
  · intro j hj; have := mem_Ico.1 hj; exact ⟨n - j, mem_Ico.2 (by omega), by omega⟩
  · intro i _; rfl

theorem sum_weight' {n k : ℕ} (hk : 1 < k) (hkn : k ≤ n) :
    1 + ∑ i ∈ Ico 1 k, (n - 1 - i) = (2 * n - k) * (k - 1) / 2 - (k - 2) := by
  rw [← sum_weight (by omega) hkn]
  have h : ∑ i ∈ Ico 1 k, (n - i) = ∑ i ∈ Ico 1 k, (n - 1 - i) + (k - 1) := by
    have : ∑ i ∈ Ico 1 k, (n - i) = ∑ i ∈ Ico 1 k, ((n - 1 - i) + 1) :=
      sum_congr rfl fun i hi => by have := mem_Ico.1 hi; omega
    rw [this, sum_add_distrib]
    simp
  omega

theorem condI_lower (n k : ℕ) (hk : 1 < k) (hkn : k ≤ n) (J : Fin n → List (Fin (n - 1)))
    (hJ : (machineS n).CondI (univ.filter fun s => s.val < k) J) :
    (2 * n - k) * (k - 1) / 2 ≤ expLength (univ.filter fun s : Fin n => s.val < k) J := by
  have h1 := subset_seen (M := machineS n) rfl
    (fun s a h => by simp only [machineS, decide_eq_true_eq] at h; exact h.1) hk hkn J hJ
  have h2 := sum_le_sum_of_subset (f := fun s : Fin n => n - s.val) h1
  rw [sum_fin_eq hkn fun i => n - i, sum_weight (by omega) hkn] at h2
  have h3 : (J ⟨0, by omega⟩).length ≤ expLength (univ.filter fun s : Fin n => s.val < k) J :=
    le_sup (f := fun p => (J p).length) (mem_filter.2 ⟨mem_univ _, by simp only; omega⟩)
  exact h2.trans ((weightS _).trans h3)

theorem condI_lowerT (n k : ℕ) (hk : 1 < k) (hkn : k ≤ n) (J : Fin n → List (Fin (n - 1)))
    (hJ : (machineT n).CondI (univ.filter fun s => s.val < k) J) :
    (2 * n - k) * (k - 1) / 2 - (k - 2) ≤
      expLength (univ.filter fun s : Fin n => s.val < k) J := by
  have h1 := subset_seen (M := machineT n) rfl
    (fun s a h => by simpa only [machineT, decide_eq_true_eq] using h) hk hkn J hJ
  have h2 := sum_le_sum_of_subset (f := fun s : Fin n => n - 1 - s.val) h1
  rw [sum_fin_eq hkn fun i => n - 1 - i] at h2
  have hne : J ⟨0, by omega⟩ ≠ [] := by
    intro h0
    have := h1 (mem_filter.2 ⟨mem_univ (⟨1, by omega⟩ : Fin n), le_refl _, hk⟩)
    rw [h0] at this
    simp [seen, outs] at this
  have h3 : (J ⟨0, by omega⟩).length ≤ expLength (univ.filter fun s : Fin n => s.val < k) J :=
    le_sup (f := fun p => (J p).length) (mem_filter.2 ⟨mem_univ _, by simp only; omega⟩)
  have h4 := weightT _ hne
  rw [← sum_weight' hk hkn]
  omega

theorem card_first {n k : ℕ} (hkn : k ≤ n) :
    (univ.filter fun s : Fin n => s.val < k).card = k := by
  have : (univ.filter fun s : Fin n => s.val < k).image Fin.val = range k := by
    ext i
    simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
    exact ⟨fun ⟨s, h, e⟩ => e ▸ h, fun h => ⟨⟨i, by omega⟩, h, rfl⟩⟩
  rw [← card_image_of_injective _ Fin.val_injective, this, card_range]

/-- With an upper bound for all sets and a lower bound for one, the bound is the
least length of experiments and of uniform experiments. -/
theorem minimal_of_bounds {Q I O : Type*} (M : Machine Q I O) (A : Finset Q) (b : ℕ)
    (hup : ∃ J : Q → List I, M.IsUniformExperiment A J ∧ expLength A J ≤ b)
    (hlow : ∀ J : Q → List I, M.CondI A J → b ≤ expLength A J) :
    M.IsMinimalLength A b ∧ M.IsMinimalUniformLength A b := by
  obtain ⟨J, hJ, hle⟩ := hup
  have heq := le_antisymm hle (hlow J hJ.1.condI)
  refine ⟨⟨⟨J, hJ.1, heq⟩, ?_⟩, ⟨⟨J, hJ, heq⟩, ?_⟩⟩
  · rintro l ⟨K, hK, rfl⟩
    exact hlow K hK.condI
  · rintro l ⟨K, hK, rfl⟩
    exact hlow K hK.1.condI

theorem minimalS (n k : ℕ) (hk : 1 < k) (hkn : k ≤ n) :
    (machineS n).IsMinimalLength (univ.filter fun s => s.val < k)
      ((2 * n - k) * (k - 1) / 2) ∧
    (machineS n).IsMinimalUniformLength (univ.filter fun s => s.val < k)
      ((2 * n - k) * (k - 1) / 2) :=
  minimal_of_bounds (machineS n) (univ.filter fun s => s.val < k) ((2 * n - k) * (k - 1) / 2)
    (by
      have h := exists_general (machineS n) (machineS_distinguished n)
        (univ.filter fun s => s.val < k) (by rwa [card_first hkn])
      rwa [card_first hkn, Fintype.card_fin] at h)
    (condI_lower n k hk hkn)

theorem minimalT (n k : ℕ) (hk : 1 < k) (hkn : k ≤ n) :
    (machineT n).IsMinimalLength (univ.filter fun s => s.val < k)
      ((2 * n - k) * (k - 1) / 2 - (k - 2)) ∧
    (machineT n).IsMinimalUniformLength (univ.filter fun s => s.val < k)
      ((2 * n - k) * (k - 1) / 2 - (k - 2)) :=
  minimal_of_bounds (machineT n) (univ.filter fun s => s.val < k)
    ((2 * n - k) * (k - 1) / 2 - (k - 2))
    (by
      have h := exists_indep (machineT n) (machineT_distinguished n)
        (machineT_indep n) (univ.filter fun s => s.val < k) (by rwa [card_first hkn])
      rwa [card_first hkn, Fintype.card_fin] at h)
    (condI_lowerT n k hk hkn)

theorem greatest_general (n k : ℕ) (hk : 1 < k) (hkn : k ≤ n) :
    IsGreatest {l | ∃ (I O : Type) (_ : Finite I) (_ : Finite O)
        (M : Machine (Fin n) I O) (A : Finset (Fin n)),
        M.Distinguished ∧ A.card = k ∧ M.IsMinimalLength A l}
      ((2 * n - k) * (k - 1) / 2) := by
  refine ⟨⟨_, _, inferInstance, inferInstance, machineS n, _, machineS_distinguished n,
    card_first hkn, (minimalS n k hk hkn).1⟩, ?_⟩
  rintro l ⟨I, O, _, _, M, A, hM, rfl, hl⟩
  obtain ⟨J, hJ, hle⟩ := exists_general M hM A hk
  rw [Fintype.card_fin] at hle
  exact (hl.2 ⟨J, hJ.1, rfl⟩).trans hle

theorem greatest_general_uniform (n k : ℕ) (hk : 1 < k) (hkn : k ≤ n) :
    IsGreatest {l | ∃ (I O : Type) (_ : Finite I) (_ : Finite O)
        (M : Machine (Fin n) I O) (A : Finset (Fin n)),
        M.Distinguished ∧ A.card = k ∧ M.IsMinimalUniformLength A l}
      ((2 * n - k) * (k - 1) / 2) := by
  refine ⟨⟨_, _, inferInstance, inferInstance, machineS n, _, machineS_distinguished n,
    card_first hkn, (minimalS n k hk hkn).2⟩, ?_⟩
  rintro l ⟨I, O, _, _, M, A, hM, rfl, hl⟩
  obtain ⟨J, hJ, hle⟩ := exists_general M hM A hk
  rw [Fintype.card_fin] at hle
  exact (hl.2 ⟨J, hJ, rfl⟩).trans hle

theorem greatest_indep (n k : ℕ) (hk : 1 < k) (hkn : k ≤ n) :
    IsGreatest {l | ∃ (I O : Type) (_ : Finite I) (_ : Finite O)
        (M : Machine (Fin n) I O) (A : Finset (Fin n)),
        M.Distinguished ∧ M.InputIndependent ∧ A.card = k ∧ M.IsMinimalLength A l}
      ((2 * n - k) * (k - 1) / 2 - (k - 2)) := by
  refine ⟨⟨_, _, inferInstance, inferInstance, machineT n, _, machineT_distinguished n,
    machineT_indep n, card_first hkn, (minimalT n k hk hkn).1⟩, ?_⟩
  rintro l ⟨I, O, _, _, M, A, hM, hI, rfl, hl⟩
  obtain ⟨J, hJ, hle⟩ := exists_indep M hM hI A hk
  rw [Fintype.card_fin] at hle
  exact (hl.2 ⟨J, hJ.1, rfl⟩).trans hle

theorem greatest_indep_uniform (n k : ℕ) (hk : 1 < k) (hkn : k ≤ n) :
    IsGreatest {l | ∃ (I O : Type) (_ : Finite I) (_ : Finite O)
        (M : Machine (Fin n) I O) (A : Finset (Fin n)),
        M.Distinguished ∧ M.InputIndependent ∧ A.card = k ∧ M.IsMinimalUniformLength A l}
      ((2 * n - k) * (k - 1) / 2 - (k - 2)) := by
  refine ⟨⟨_, _, inferInstance, inferInstance, machineT n, _, machineT_distinguished n,
    machineT_indep n, card_first hkn, (minimalT n k hk hkn).2⟩, ?_⟩
  rintro l ⟨I, O, _, _, M, A, hM, hI, rfl, hl⟩
  obtain ⟨J, hJ, hle⟩ := exists_indep M hM hI A hk
  rw [Fintype.card_fin] at hle
  exact (hl.2 ⟨J, hJ, rfl⟩).trans hle

end Hibbard1961
