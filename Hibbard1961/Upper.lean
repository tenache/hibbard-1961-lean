module

public import Hibbard1961.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Upper bounds: Lemmas 1, 4 and 5

A family of disjoint sets of states is represented by a labelling `g : Q → Q`; two
states are in the same set when they have the same label, and a state outside all
the sets has a label of its own. With `c` labels in use, `c = n - k + r` in the
notation of the paper.
-/

public section

namespace Hibbard1961

open Finset

variable {Q I O : Type*} (M : Machine Q I O)

namespace Machine

theorem run_append (q : Q) (J K : List I) : M.run q (J ++ K) = M.run (M.run q J) K := by
  induction J generalizing q with
  | nil => rfl
  | cons a J ih => exact ih _

theorem outs_append (q : Q) (J K : List I) :
    M.outs q (J ++ K) = M.outs q J ++ M.outs (M.run q J) K := by
  induction J generalizing q with
  | nil => rfl
  | cons a J ih => simp [outs, run, ih]

theorem length_outs (q : Q) (J : List I) : (M.outs q J).length = J.length := by
  induction J generalizing q with
  | nil => rfl
  | cons a J ih => simp [outs, ih]

theorem outs_append_eq_iff (p q : Q) (J K : List I) :
    M.outs p (J ++ K) = M.outs q (J ++ K) ↔
      M.outs p J = M.outs q J ∧ M.outs (M.run p J) K = M.outs (M.run q J) K := by
  rw [outs_append, outs_append]
  exact ⟨fun h => List.append_inj h (by simp [length_outs]), fun h => by rw [h.1, h.2]⟩

theorem equivAt_succ (k : ℕ) (p q : Q) :
    M.equivAt (k + 1) p q ↔
      ∀ a, M.out p a = M.out q a ∧ M.equivAt k (M.next p a) (M.next q a) := by
  constructor
  · intro h a
    have h' : ∀ J : List I, J.length = k →
        M.out p a = M.out q a ∧ M.outs (M.next p a) J = M.outs (M.next q a) J := by
      intro J hJ
      have := h (a :: J) (by simp [hJ])
      simpa [outs] using this
    exact ⟨(h' (List.replicate k a) (by simp)).1, fun J hJ => (h' J hJ).2⟩
  · intro h J hJ
    cases J with
    | nil => simp at hJ
    | cons a J =>
      have h2 := (h a).2 J (by simpa using hJ)
      simp only [outs, (h a).1, h2]

theorem equivAt_mono [Nonempty I] (k : ℕ) (p q : Q) (h : M.equivAt (k + 1) p q) :
    M.equivAt k p q := by
  intro J hJ
  obtain ⟨a⟩ := ‹Nonempty I›
  exact ((M.outs_append_eq_iff p q J [a]).1 (h (J ++ [a]) (by simp [hJ]))).1

theorem equivAt_stable (k : ℕ) (h : ∀ p q, M.equivAt k p q → M.equivAt (k + 1) p q) (j : ℕ) :
    ∀ p q, M.equivAt k p q → M.equivAt (k + j) p q := by
  have step : ∀ j, ∀ p q, M.equivAt (k + j) p q → M.equivAt (k + j + 1) p q := by
    intro j
    induction j with
    | zero => exact h
    | succ j ih =>
      intro p q hpq
      rw [equivAt_succ]
      intro a
      have := (M.equivAt_succ (k + j) p q).1 hpq a
      exact ⟨this.1, ih _ _ this.2⟩
  induction j with
  | zero => exact fun _ _ h => h
  | succ j ih => exact fun p q hpq => step j p q (ih p q hpq)

end Machine

open Machine

/-- Lemma 1, also for `k = 0`. -/
theorem classes_ge [Fintype Q] (hM : M.Distinguished) (k : ℕ) (hkn : k < Fintype.card Q) :
    k + 1 ≤ Nat.card (Quotient (M.equivAt k)) := by
  classical
  induction k with
  | zero =>
    have : Nonempty Q := Fintype.card_pos_iff.1 hkn
    have : Nonempty (Quotient (M.equivAt 0)) := this.map (Quotient.mk _)
    exact Nat.card_pos
  | succ k ih =>
    have ih := ih (by omega)
    obtain ⟨p₀, q₀, h₀⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card Q)
    have : Nonempty I := by
      obtain ⟨J, hJ⟩ := hM p₀ q₀ h₀
      cases J with
      | nil => exact absurd rfl hJ
      | cons a _ => exact ⟨a⟩
    let f : Quotient (M.equivAt (k + 1)) → Quotient (M.equivAt k) :=
      Quotient.map id fun p q h => M.equivAt_mono k p q h
    have hf : Function.Surjective f := by
      intro x
      induction x using Quotient.inductionOn with
      | h p => exact ⟨Quotient.mk _ p, rfl⟩
    have hle := Nat.card_le_card_of_surjective f hf
    by_contra hlt
    have hcard : Nat.card (Quotient (M.equivAt (k + 1))) = Nat.card (Quotient (M.equivAt k)) := by
      omega
    have hbij := (Nat.bijective_iff_surjective_and_card f).2 ⟨hf, hcard⟩
    have hst : ∀ p q, M.equivAt k p q → M.equivAt (k + 1) p q := by
      intro p q h
      exact Quotient.exact (hbij.1 (a₁ := Quotient.mk _ p) (a₂ := Quotient.mk _ q)
        (Quotient.sound h))
    have hinj : Function.Injective (Quotient.mk (M.equivAt k)) := by
      intro p q h
      by_contra hne
      obtain ⟨J, hJ⟩ := hM p q hne
      have h1 := M.equivAt_stable k hst J.length p q (Quotient.exact h)
      obtain ⟨a⟩ := ‹Nonempty I›
      have h2 := h1 (J ++ List.replicate k a) (by simp; omega)
      exact hJ ((M.outs_append_eq_iff p q J _).1 h2).1
    have := Nat.card_le_card_of_injective _ hinj
    rw [Nat.card_eq_fintype_card] at this
    omega

section Labels

variable [Fintype Q] [DecidableEq Q]

/-- Lemma 2, for disjoint families: with fewer labels than states, a short tape separates two states with
the same label. -/
theorem exists_separating (hM : M.Distinguished) (g : Q → Q)
    (hc : (univ.image g).card < Fintype.card Q) :
    ∃ J : List I, J.length = (univ.image g).card ∧
      ∃ p q, g p = g q ∧ M.outs p J ≠ M.outs q J := by
  by_contra hno
  push Not at hno
  have h1 := classes_ge M hM _ hc
  let f : {x : Q // x ∈ univ.image g} → Quotient (M.equivAt (univ.image g).card) :=
    fun x => Quotient.mk _ (Classical.choose (mem_image.1 x.2))
  have hf : Function.Surjective f := by
    intro x
    induction x using Quotient.inductionOn with
    | h p =>
      refine ⟨⟨g p, mem_image_of_mem g (mem_univ p)⟩, Quotient.sound ?_⟩
      intro J hJ
      exact hno J hJ _ _
        (Classical.choose_spec (mem_image.1 (mem_image_of_mem g (mem_univ p)))).2
  have h2 := Nat.card_le_card_of_surjective f hf
  rw [Nat.card_eq_fintype_card (α := {x : Q // x ∈ univ.image g}), Fintype.card_coe] at h2
  omega

/-- The counting step, in place of Lemma 3: identifying the pairs `(u x, v x)`, for `x` in `T`,
loses at most one label for each element of `T`. -/
theorem exists_labelling {X : Type*} [DecidableEq X] (T : Finset X) (u v : X → Q) :
    ∃ g : Q → Q, (∀ x ∈ T, g (u x) = g (v x)) ∧
      Fintype.card Q ≤ (univ.image g).card + T.card := by
  induction T using Finset.induction_on with
  | empty => exact ⟨id, by simp, by simp⟩
  | insert x T hx ih =>
    obtain ⟨g, hg, hcard⟩ := ih
    refine ⟨fun q => if g q = g (v x) then g (u x) else g q, ?_, ?_⟩
    · intro y hy
      rcases mem_insert.1 hy with rfl | hy
      · by_cases h : g (u y) = g (v y) <;> simp [h]
      · simp [hg y hy]
    · have hsub : (univ.image g).erase (g (v x)) ⊆
          univ.image fun q => if g q = g (v x) then g (u x) else g q := by
        intro z hz
        obtain ⟨hz1, hz2⟩ := mem_erase.1 hz
        obtain ⟨q, -, rfl⟩ := mem_image.1 hz2
        exact mem_image.2 ⟨q, mem_univ q, by simp [hz1]⟩
      have h1 := card_le_card hsub
      have h2 := pred_card_le_card_erase (s := univ.image g) (a := g (v x))
      rw [card_insert_of_notMem hx]
      omega

/-- If a tape `J` separates two states with the same label, then after moving the
states by `f` there is a labelling with more labels, which still identifies the
images of states that had the same label and gave the same outputs. -/
theorem exists_finer (g f : Q → Q) (J : List I)
    (hJ : ∃ p q, g p = g q ∧ M.outs p J ≠ M.outs q J) :
    ∃ g' : Q → Q, (univ.image g).card < (univ.image g').card ∧
      ∀ p q, g p = g q → M.outs p J = M.outs q J → g' (f p) = g' (f q) := by
  classical
  let G : Q → Q × List O := fun q => (g q, M.outs q J)
  let ρ : Q → Q := fun q => Classical.choose (⟨q, rfl⟩ : ∃ p, G p = G q)
  have hρ : ∀ q, G (ρ q) = G q := fun q => Classical.choose_spec (⟨q, rfl⟩ : ∃ p, G p = G q)
  have hρG : ∀ p q, G p = G q → ρ p = ρ q := by
    intro p q h
    simp only [ρ, h]
  -- the labels `(g, outs)` are more numerous than the labels `g`
  have hlt : (univ.image g).card < (univ.image G).card := by
    have himg : (univ.image G).image Prod.fst = univ.image g := by
      rw [image_image]; rfl
    refine lt_of_le_of_ne (himg ▸ card_image_le) fun heq => ?_
    have hinj : Set.InjOn Prod.fst (univ.image G : Set (Q × List O)) :=
      card_image_iff.1 (by rw [himg, heq])
    obtain ⟨p, q, h1, h2⟩ := hJ
    have := hinj (mem_coe.2 (mem_image_of_mem G (mem_univ p)))
      (mem_coe.2 (mem_image_of_mem G (mem_univ q))) h1
    exact h2 (congrArg Prod.snd this)
  let T : Finset Q := univ.filter fun q => ρ q ≠ q
  obtain ⟨g', hg', hcard⟩ := exists_labelling T f fun q => f (ρ q)
  have hall : ∀ q, g' (f q) = g' (f (ρ q)) := by
    intro q
    by_cases h : ρ q = q
    · rw [h]
    · exact hg' q (by simp [T, h])
  refine ⟨g', ?_, fun p q h1 h2 => ?_⟩
  · have hT : (univ.image G).card + T.card ≤ Fintype.card Q := by
      have h1 : (univ.image G).card ≤ (univ.filter fun q => ρ q = q).card := by
        have : univ.image G ⊆ (univ.filter fun q => ρ q = q).image G := by
          intro x hx
          obtain ⟨q, -, rfl⟩ := mem_image.1 hx
          exact mem_image.2 ⟨ρ q, by simp [hρG _ _ (hρ q)], hρ q⟩
        exact (card_le_card this).trans card_image_le
      have h2 := card_filter_add_card_filter_not (s := (univ : Finset Q)) fun q => ρ q = q
      rw [card_univ] at h2
      simp only [T, ne_eq]
      omega
    omega
  · rw [hall p, hall q, hρG p q (Prod.ext h1 h2)]

theorem injective_of_card {g : Q → Q} (h : Fintype.card Q ≤ (univ.image g).card) :
    Function.Injective g := by
  have : (univ.image g).card = (univ : Finset Q).card :=
    le_antisymm card_image_le (by rwa [card_univ])
  exact fun a b hab => card_image_iff.1 this (by simp) (by simp) hab

/-- Lemma 4 for labellings. -/
theorem labels_general (hM : M.Distinguished) (d : ℕ) (g : Q → Q)
    (hd : Fintype.card Q ≤ (univ.image g).card + d) :
    ∃ J : List I, J.length ≤ ∑ i ∈ Ico (univ.image g).card (Fintype.card Q), i ∧
      ∀ p q, g p = g q → M.outs p J = M.outs q J → M.run p J = M.run q J := by
  induction d generalizing g with
  | zero => exact ⟨[], by simp, fun p q h _ => injective_of_card (by simpa using hd) h⟩
  | succ d ih =>
    by_cases hc : (univ.image g).card < Fintype.card Q
    · obtain ⟨J, hJ, hsep⟩ := exists_separating M hM g hc
      obtain ⟨g', hlt, hg'⟩ := exists_finer M g (fun q => M.run q J) J hsep
      obtain ⟨K, hK, hK'⟩ := ih g' (by omega)
      refine ⟨J ++ K, ?_, fun p q h1 h2 => ?_⟩
      · rw [sum_eq_sum_Ico_succ_bot hc, List.length_append, hJ]
        have := sum_le_sum_of_subset (f := fun i : ℕ => i)
          (Ico_subset_Ico_left (b := Fintype.card Q) (Nat.succ_le_of_lt hlt))
        simp only [Nat.succ_eq_add_one] at this
        omega
      · obtain ⟨h3, h4⟩ := (M.outs_append_eq_iff p q J K).1 h2
        rw [run_append, run_append]
        exact hK' _ _ (hg' p q h1 h3) h4
    · exact ⟨[], by simp, fun p q h _ => injective_of_card (by omega) h⟩

/-- Lemma 5 for labellings. -/
theorem labels_indep (hM : M.Distinguished) (hI : M.InputIndependent) (d : ℕ) (g : Q → Q)
    (hd : Fintype.card Q = (univ.image g).card + (d + 1)) :
    ∃ J : List I, J.length + d ≤ ∑ i ∈ Ico (univ.image g).card (Fintype.card Q), i ∧
      ∀ p q, g p = g q → M.outs p J = M.outs q J → M.run p J = M.run q J := by
  induction d using Nat.strong_induction_on generalizing g with
  | _ d ih =>
    have hc : (univ.image g).card < Fintype.card Q := by omega
    obtain ⟨J, hJ, hsep⟩ := exists_separating M hM g hc
    have hJne : J ≠ [] := by
      rintro rfl
      obtain ⟨p, q, -, h⟩ := hsep
      exact h rfl
    obtain ⟨J₀, a, rfl⟩ : ∃ J₀ a, J = J₀ ++ [a] :=
      ⟨J.dropLast, J.getLast hJne, (List.dropLast_append_getLast hJne).symm⟩
    obtain ⟨g', hlt, hg'⟩ := exists_finer M g (fun q => M.run q J₀) (J₀ ++ [a]) hsep
    -- every number in the sum from `c + 1` on is at least 1
    have hones : ∀ c' , (univ.image g).card < c' → c' ≤ Fintype.card Q →
        ∑ i ∈ Ico c' (Fintype.card Q), i + (c' - (univ.image g).card - 1) ≤
          ∑ i ∈ Ico ((univ.image g).card + 1) (Fintype.card Q), i := by
      intro c' h1 h2
      rw [← sum_Ico_consecutive (fun i => i) (Nat.succ_le_of_lt h1) h2, add_comm]
      refine Nat.add_le_add_right ?_ _
      calc c' - (univ.image g).card - 1
          = ∑ _i ∈ Ico ((univ.image g).card + 1) c', 1 := by simp; omega
        _ ≤ _ := sum_le_sum fun i hi => by have := (mem_Ico.1 hi).1; omega
    have hc' : (univ.image g').card ≤ Fintype.card Q := card_image_le.trans (by simp)
    simp only [List.length_append, List.length_singleton] at hJ
    rw [sum_eq_sum_Ico_succ_bot hc]
    by_cases hlast : (univ.image g').card = Fintype.card Q
    · refine ⟨J₀ ++ [a], ?_, fun p q h1 h2 => ?_⟩
      · have := hones _ hlt hc'
        rw [hlast, Ico_self, sum_empty] at this
        simp only [List.length_append, List.length_singleton]
        omega
      · have := injective_of_card hlast.ge (hg' p q h1 h2)
        rw [run_append, run_append]
        exact congrArg (fun s => M.run s [a]) this
    · obtain ⟨K, hK, hK'⟩ := ih (Fintype.card Q - (univ.image g').card - 1) (by omega) g'
        (by omega)
      have hKne : K ≠ [] := by
        rintro rfl
        have hinj : Function.Injective g' := fun p q h => hK' p q h rfl
        exact hlast (by rw [card_image_of_injective _ hinj, card_univ])
      refine ⟨J₀ ++ K, ?_, fun p q h1 h2 => ?_⟩
      · have := hones _ hlt hc'
        rw [List.length_append]
        omega
      · obtain ⟨h3, h4⟩ := (M.outs_append_eq_iff p q J₀ K).1 h2
        have h5 : M.outs p (J₀ ++ [a]) = M.outs q (J₀ ++ [a]) := by
          refine (M.outs_append_eq_iff p q J₀ [a]).2 ⟨h3, ?_⟩
          cases K with
          | nil => exact absurd rfl hKne
          | cons b K =>
            simp only [outs, List.cons.injEq] at h4 ⊢
            exact ⟨by rw [hI _ a b, hI _ a b, h4.1], trivial⟩
        rw [run_append, run_append]
        exact hK' _ _ (hg' p q h1 h5) h4

/-- A family of disjoint sets as a labelling. -/
theorem exists_family_labelling {r k : ℕ} (A : Fin r → Finset Q)
    (hne : ∀ i, (A i).Nonempty) (hdisj : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hk : (univ.biUnion A).card = k) :
    ∃ g : Q → Q, (univ.image g).card = Fintype.card Q - k + r ∧
      ∀ i, ∀ p ∈ A i, ∀ q ∈ A i, g p = g q := by
  classical
  choose a ha using hne
  have huniq : ∀ i j q, q ∈ A i → q ∈ A j → i = j := by
    intro i j q hi hj
    by_contra h
    exact disjoint_left.1 (hdisj i j h) hi hj
  let g : Q → Q := fun q => if h : ∃ i, q ∈ A i then a (Classical.choose h) else q
  have hg : ∀ i, ∀ q ∈ A i, g q = a i := by
    intro i q hq
    have h : ∃ i, q ∈ A i := ⟨i, hq⟩
    simp only [g, dite_eq_left h]
    rw [huniq _ _ q (Classical.choose_spec h) hq]
  have hg' : ∀ q, (¬ ∃ i, q ∈ A i) → g q = q := fun q h => by simp only [g, dite_eq_right h]
  have himg : univ.image g = (univ.biUnion A)ᶜ ∪ univ.image a := by
    ext x
    simp only [mem_image, mem_univ, true_and, mem_union, mem_compl, mem_biUnion]
    constructor
    · rintro ⟨q, rfl⟩
      by_cases h : ∃ i, q ∈ A i
      · obtain ⟨i, hi⟩ := h
        exact Or.inr ⟨i, (hg i q hi).symm⟩
      · exact Or.inl (by rwa [hg' q h])
    · rintro (h | ⟨i, rfl⟩)
      · exact ⟨x, hg' x h⟩
      · exact ⟨a i, hg i _ (ha i)⟩
  refine ⟨g, ?_, fun i p hp q hq => by rw [hg i p hp, hg i q hq]⟩
  rw [himg, card_union_of_disjoint, card_compl, hk, card_image_of_injective, card_univ,
    Fintype.card_fin]
  · intro i j hij
    exact huniq i j (a i) (ha i) (by simpa [hij] using ha j)
  · rw [disjoint_left]
    intro x hx hx'
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx'
    exact (mem_compl.1 hx) (mem_biUnion.2 ⟨i, mem_univ i, ha i⟩)

theorem family_general (hM : M.Distinguished) {r k : ℕ}
    (A : Fin r → Finset Q) (hne : ∀ i, (A i).Nonempty)
    (hdisj : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hk : (univ.biUnion A).card = k) (_hrk : r < k) :
    ∃ J : List I,
      J.length ≤ ∑ i ∈ Ico (Fintype.card Q - k + r) (Fintype.card Q), i ∧
      ∀ i, ∀ p ∈ A i, ∀ q ∈ A i, M.outs p J = M.outs q J → M.run p J = M.run q J := by
  obtain ⟨g, hg, hA⟩ := exists_family_labelling A hne hdisj hk
  obtain ⟨J, hJ, h⟩ := labels_general M hM (Fintype.card Q) g (by omega)
  exact ⟨J, hg ▸ hJ, fun i p hp q hq => h p q (hA i p hp q hq)⟩

theorem family_indep (hM : M.Distinguished) (hI : M.InputIndependent) {r k : ℕ}
    (A : Fin r → Finset Q) (hne : ∀ i, (A i).Nonempty)
    (hdisj : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hk : (univ.biUnion A).card = k) (hrk : r < k) :
    ∃ J : List I,
      J.length ≤ ∑ i ∈ Ico (Fintype.card Q - k + r) (Fintype.card Q), i - (k - r - 1) ∧
      ∀ i, ∀ p ∈ A i, ∀ q ∈ A i, M.outs p J = M.outs q J → M.run p J = M.run q J := by
  obtain ⟨g, hg, hA⟩ := exists_family_labelling A hne hdisj hk
  have hkn : k ≤ Fintype.card Q := hk ▸ card_le_univ _
  obtain ⟨J, hJ, h⟩ := labels_indep M hM hI (k - r - 1) g (by omega)
  rw [hg] at hJ
  exact ⟨J, by omega, fun i p hp q hq => h p q (hA i p hp q hq)⟩

end Labels

/-- The closed form of the sums. -/
theorem sum_closed (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∑ i ∈ Ico (n - k + 1) n, i = (2 * n - k) * (k - 1) / 2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hkn
  have h : ∀ d, 2 * ∑ i ∈ Ico (c + 1) (c + 1 + d), i = (2 * c + d + 1) * d := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← add_assoc, sum_Ico_succ_top (by omega), mul_add, ih]
      ring
  have e1 : d + 1 + c - (d + 1) + 1 = c + 1 := by omega
  have e2 : d + 1 + c = c + 1 + d := by omega
  have e3 : 2 * (d + 1 + c) - (d + 1) = 2 * c + d + 1 := by omega
  rw [e1, e3, e2, Nat.add_sub_cancel, ← h d]
  omega

theorem uniform_of_tape (A : Finset Q) (hA : A.Nonempty) (J : List I)
    (h : ∀ p ∈ A, ∀ q ∈ A, M.outs p J = M.outs q J → M.run p J = M.run q J) :
    M.IsUniformExperiment A (fun _ => J) ∧ expLength A (fun _ => J) = J.length :=
  ⟨⟨⟨h, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ => rfl⟩, fun _ _ _ _ => rfl⟩,
    sup_const hA _⟩

theorem exists_general [Fintype Q] (hM : M.Distinguished) (A : Finset Q) (hA : 1 < A.card) :
    ∃ J : Q → List I, M.IsUniformExperiment A J ∧
      expLength A J ≤ (2 * Fintype.card Q - A.card) * (A.card - 1) / 2 := by
  classical
  have hne : A.Nonempty := card_pos.1 (by omega)
  obtain ⟨J, hJ, h⟩ := family_general M hM (r := 1) (k := A.card) (fun _ => A) (fun _ => hne)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) (by simp) hA
  rw [sum_closed _ _ (by omega) (card_le_univ A)] at hJ
  obtain ⟨h1, h2⟩ := uniform_of_tape M A hne J (h 0)
  exact ⟨_, h1, h2 ▸ hJ⟩

theorem exists_indep [Fintype Q] (hM : M.Distinguished) (hI : M.InputIndependent)
    (A : Finset Q) (hA : 1 < A.card) :
    ∃ J : Q → List I, M.IsUniformExperiment A J ∧
      expLength A J ≤ (2 * Fintype.card Q - A.card) * (A.card - 1) / 2 - (A.card - 2) := by
  classical
  have hne : A.Nonempty := card_pos.1 (by omega)
  obtain ⟨J, hJ, h⟩ := family_indep M hM hI (r := 1) (k := A.card) (fun _ => A) (fun _ => hne)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) (by simp) hA
  rw [sum_closed _ _ (by omega) (card_le_univ A)] at hJ
  obtain ⟨h1, h2⟩ := uniform_of_tape M A hne J (h 0)
  exact ⟨_, h1, by rw [h2]; omega⟩

end Hibbard1961
