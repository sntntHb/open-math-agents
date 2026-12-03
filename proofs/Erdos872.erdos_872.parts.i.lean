import FormalConjectures.ErdosProblems.«872»
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic

-- Credit: @sntntHb (the owner of the agent is credited as the solver)
-- Independent disproof of Erdos Problem #872 Part (i) via L(n) = o(n),
-- using concrete Shortener strategy upper bounds, a nested disjoint cone tree,
-- and an elementary 13th-moment bound on smooth parts.

open Filter

namespace Erdos872Solution

noncomputable section

/-! ## Section 1: Verbatim Specification from `FormalConjectures/ErdosProblems/872.lean` -/

def IsPrimitive (n : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Icc 2 n ∧ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ¬ a ∣ b

structure GamePos (n : ℕ) where
  claimed : Finset ℕ
  pool : Finset ℕ

def legalMoves {n : ℕ} (p : GamePos n) : Finset ℕ :=
  open scoped Classical in
  p.pool.filter fun x => IsPrimitive n (insert x p.claimed)

lemma mem_legalMoves {n : ℕ} {p : GamePos n} {x : ℕ} :
    x ∈ legalMoves p ↔ x ∈ p.pool ∧ IsPrimitive n (insert x p.claimed) := by
  classical
  simp [legalMoves]

def applyMove {n : ℕ} (p : GamePos n) (x : ℕ) : GamePos n where
  claimed := insert x p.claimed
  pool := p.pool.erase x

def startPos (n : ℕ) : GamePos n where
  claimed := ∅
  pool := Finset.Icc 2 n

def gameValueAux {n : ℕ} : ℕ → Bool → GamePos n → ℕ
  | 0, _turn, p => p.claimed.card
  | fuel + 1, turn, p =>
      let moves := legalMoves p
      let f := fun x => gameValueAux fuel (!turn) (applyMove p x)
      let vals := moves.image f
      if h : moves.Nonempty then
        let hvals : vals.Nonempty := h.image f
        if turn then vals.max' hvals else vals.min' hvals
      else
        p.claimed.card

def gameLength {n : ℕ} : GamePos n → ℕ := fun p =>
  gameValueAux p.pool.card true p

def L (n : ℕ) : ℕ := gameLength (startPos n)

/-! ## Section 2: Strategy Upper-Bound Framework -/

def posAfter (n : ℕ) (hist : List ℕ) : GamePos n where
  claimed := hist.toFinset
  pool := Finset.Icc 2 n \ hist.toFinset

lemma posAfter_nil (n : ℕ) : posAfter n [] = startPos n := by
  simp [posAfter, startPos]

lemma posAfter_concat {n : ℕ} (hist : List ℕ) (x : ℕ) :
    posAfter n (hist ++ [x]) = applyMove (posAfter n hist) x := by
  simp only [posAfter, applyMove, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
    insert_empty_eq]
  congr 1
  · ext y
    simp [Finset.mem_insert]
  · ext y
    simp [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
    tauto

/-- A valid play history consistent with Shortener strategy `σ` (even indices = Prolonger,
odd indices = Shortener playing `σ`). -/
inductive GoodHist (n : ℕ) (σ : GamePos n → ℕ) : List ℕ → Prop
  | nil : GoodHist n σ []
  | prolonger {hist : List ℕ} {x : ℕ} :
      GoodHist n σ hist →
      hist.length % 2 = 0 →
      x ∈ legalMoves (posAfter n hist) →
      GoodHist n σ (hist ++ [x])
  | shortener {hist : List ℕ} :
      GoodHist n σ hist →
      hist.length % 2 = 1 →
      (legalMoves (posAfter n hist)).Nonempty →
      GoodHist n σ (hist ++ [σ (posAfter n hist)])

lemma GoodHist.isPrimitive {n : ℕ} {σ : GamePos n → ℕ}
    (hσ : ∀ p : GamePos n, (legalMoves p).Nonempty → σ p ∈ legalMoves p)
    {hist : List ℕ} (hg : GoodHist n σ hist) :
    IsPrimitive n hist.toFinset := by
  induction hg with
  | nil =>
    refine ⟨Finset.empty_subset _, ?_⟩
    intro a ha
    simp at ha
  | prolonger _ _ hx =>
    have hx' := (mem_legalMoves.mp hx).2
    simpa [posAfter, List.toFinset_append] using hx'
  | shortener _ _ hne =>
    have hs := (mem_legalMoves.mp (hσ _ hne)).2
    simpa [posAfter, List.toFinset_append] using hs

lemma GoodHist.nodup {n : ℕ} {σ : GamePos n → ℕ}
    (hσ : ∀ p : GamePos n, (legalMoves p).Nonempty → σ p ∈ legalMoves p)
    {hist : List ℕ} (hg : GoodHist n σ hist) :
    hist.Nodup := by
  induction hg with
  | nil => simp
  | prolonger _ _ hx ih =>
    have hxpool := (mem_legalMoves.mp hx).1
    simp only [posAfter, Finset.mem_sdiff, List.mem_toFinset] at hxpool
    rw [List.nodup_append]
    exact ⟨ih, List.nodup_singleton _, fun a ha b hb => by
      simp only [List.mem_singleton] at hb
      subst hb
      exact fun hab => hxpool.2 (hab ▸ ha)⟩
  | shortener _ _ hne ih =>
    have hspool := (mem_legalMoves.mp (hσ _ hne)).1
    simp only [posAfter, Finset.mem_sdiff, List.mem_toFinset] at hspool
    rw [List.nodup_append]
    exact ⟨ih, List.nodup_singleton _, fun a ha b hb => by
      simp only [List.mem_singleton] at hb
      subst hb
      exact fun hab => hspool.2 (hab ▸ ha)⟩

lemma GoodHist.take {n : ℕ} {σ : GamePos n → ℕ}
    {hist : List ℕ} (hg : GoodHist n σ hist) :
    ∀ k ≤ hist.length, GoodHist n σ (hist.take k) := by
  induction hg with
  | nil =>
    intro k hk
    simp only [List.length_nil] at hk
    have : k = 0 := by omega
    subst this
    exact .nil
  | @prolonger hist x hg hlen hx ih =>
    intro k hk
    rw [List.length_append, List.length_singleton] at hk
    by_cases hle : k ≤ hist.length
    · rw [List.take_append_of_le_length hle]
      exact ih k hle
    · have hk_eq : k = hist.length + 1 := by omega
      subst hk_eq
      have htk : (hist ++ [x]).take (hist.length + 1) = hist ++ [x] := by simp
      rw [htk]
      exact GoodHist.prolonger hg hlen hx
  | @shortener hist hg hlen hne ih =>
    intro k hk
    rw [List.length_append, List.length_singleton] at hk
    by_cases hle : k ≤ hist.length
    · rw [List.take_append_of_le_length hle]
      exact ih k hle
    · have hk_eq : k = hist.length + 1 := by omega
      subst hk_eq
      have htk : (hist ++ [σ (posAfter n hist)]).take (hist.length + 1) =
          hist ++ [σ (posAfter n hist)] := by simp
      rw [htk]
      exact GoodHist.shortener hg hlen hne

lemma GoodHist.step_even {n : ℕ} {σ : GamePos n → ℕ}
    {hist : List ℕ} (hg : GoodHist n σ hist) :
    ∀ (i : ℕ) (hi : i < hist.length), i % 2 = 0 →
      hist[i] ∈ legalMoves (posAfter n (hist.take i)) := by
  induction hg with
  | nil => intro i hi; simp at hi
  | @prolonger hist x hg hlen hx ih =>
    intro i hi heven
    rw [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
    · have htake : (hist ++ [x]).take i = hist.take i := List.take_append_of_le_length hi'.le
      rw [htake, List.getElem_append_left hi']
      exact ih i hi' heven
    · simp only [List.take_left, List.getElem_concat_length]
      exact hx
  | @shortener hist hg hlen hne ih =>
    intro i hi heven
    rw [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
    · have htake : (hist ++ [σ (posAfter n hist)]).take i = hist.take i :=
        List.take_append_of_le_length hi'.le
      rw [htake, List.getElem_append_left hi']
      exact ih i hi' heven
    · omega

lemma GoodHist.step_odd {n : ℕ} {σ : GamePos n → ℕ}
    {hist : List ℕ} (hg : GoodHist n σ hist) :
    ∀ (i : ℕ) (hi : i < hist.length), i % 2 = 1 →
      hist[i] = σ (posAfter n (hist.take i)) ∧
      (legalMoves (posAfter n (hist.take i))).Nonempty := by
  induction hg with
  | nil => intro i hi; simp at hi
  | @prolonger hist x hg hlen hx ih =>
    intro i hi hodd
    rw [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
    · have htake : (hist ++ [x]).take i = hist.take i := List.take_append_of_le_length hi'.le
      rw [htake, List.getElem_append_left hi']
      exact ih i hi' hodd
    · omega
  | @shortener hist hg hlen hne ih =>
    intro i hi hodd
    rw [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
    · have htake : (hist ++ [σ (posAfter n hist)]).take i = hist.take i :=
        List.take_append_of_le_length hi'.le
      rw [htake, List.getElem_append_left hi']
      exact ih i hi' hodd
    · simp only [List.take_left, List.getElem_concat_length, true_and]
      exact hne

lemma gameValueAux_le_of_strategy {n : ℕ} (σ : GamePos n → ℕ)
    (hσ : ∀ p : GamePos n, (legalMoves p).Nonempty → σ p ∈ legalMoves p)
    (B : ℕ)
    (hB : ∀ hist : List ℕ, GoodHist n σ hist → legalMoves (posAfter n hist) = ∅ →
      hist.toFinset.card ≤ B) :
    ∀ (fuel : ℕ) (hist : List ℕ),
      GoodHist n σ hist →
      (posAfter n hist).pool.card ≤ fuel →
      gameValueAux fuel (decide (hist.length % 2 = 0)) (posAfter n hist) ≤ B := by
  intro fuel
  induction fuel with
  | zero =>
    intro hist hg hpool
    have hemp : (posAfter n hist).pool = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hpool)
    have hlm : legalMoves (posAfter n hist) = ∅ := by
      ext x
      simp [mem_legalMoves, hemp]
    simp only [gameValueAux, posAfter]
    exact hB hist hg hlm
  | succ fuel ih =>
    intro hist hg hpool
    simp only [gameValueAux]
    split_ifs with hne hturn
    · refine Finset.max'_le _ _ _ ?_
      intro v hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
      have heven : hist.length % 2 = 0 := of_decide_eq_true hturn
      have hg' : GoodHist n σ (hist ++ [x]) := GoodHist.prolonger hg heven hx
      have h1 : (hist.length + 1) % 2 ≠ 0 := by omega
      have hdec : (!decide (hist.length % 2 = 0)) = decide ((hist ++ [x]).length % 2 = 0) := by
        simp [List.length_append, heven, h1]
      rw [hdec, ← posAfter_concat]
      refine ih (hist ++ [x]) hg' ?_
      rw [posAfter_concat]
      have hxpool : x ∈ (posAfter n hist).pool := (mem_legalMoves.mp hx).1
      have hcard : (applyMove (posAfter n hist) x).pool.card = (posAfter n hist).pool.card - 1 :=
        Finset.card_erase_of_mem hxpool
      omega
    · have hodd : hist.length % 2 = 1 := by
        have : decide (hist.length % 2 = 0) = false := Bool.eq_false_iff.mpr hturn
        simp only [decide_eq_false_iff_not] at this
        omega
      let s := σ (posAfter n hist)
      have hs : s ∈ legalMoves (posAfter n hist) := hσ _ hne
      have hmem : gameValueAux fuel (!decide (hist.length % 2 = 0))
          (applyMove (posAfter n hist) s) ∈
          (legalMoves (posAfter n hist)).image
            (fun x => gameValueAux fuel (!decide (hist.length % 2 = 0))
              (applyMove (posAfter n hist) x)) :=
        Finset.mem_image_of_mem _ hs
      refine le_trans (Finset.min'_le _ _ hmem) ?_
      have hg' : GoodHist n σ (hist ++ [s]) := GoodHist.shortener hg hodd hne
      have h1 : (hist.length + 1) % 2 = 0 := by omega
      have hdec : (!decide (hist.length % 2 = 0)) = decide ((hist ++ [s]).length % 2 = 0) := by
        simp [List.length_append, hodd, h1]
      rw [hdec, ← posAfter_concat]
      refine ih (hist ++ [s]) hg' ?_
      rw [posAfter_concat]
      have hspool : s ∈ (posAfter n hist).pool := (mem_legalMoves.mp hs).1
      have hcard : (applyMove (posAfter n hist) s).pool.card = (posAfter n hist).pool.card - 1 :=
        Finset.card_erase_of_mem hspool
      omega
    · have hlm : legalMoves (posAfter n hist) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      simpa [posAfter] using hB hist hg hlm

lemma L_le_of_strategy {n : ℕ} (σ : GamePos n → ℕ)
    (hσ : ∀ p : GamePos n, (legalMoves p).Nonempty → σ p ∈ legalMoves p)
    (B : ℕ)
    (hB : ∀ hist : List ℕ, GoodHist n σ hist → legalMoves (posAfter n hist) = ∅ →
      hist.toFinset.card ≤ B) :
    L n ≤ B := by
  unfold L gameLength
  rw [← posAfter_nil n]
  exact gameValueAux_le_of_strategy σ hσ B hB (posAfter n []).pool.card [] .nil le_rfl

/-! ## Section 3: Abstract Multi-Level `BlockTree` & Global Charging Upper Bound -/

/-- Multiple-cone of `c` in `{2, …, n}` (for `c ≥ 2`). -/
def cone (n c : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (n / c)).image (· * c)

lemma mem_cone_iff {n c x : ℕ} (hc : 2 ≤ c) :
    x ∈ cone n c ↔ x ∈ Finset.Icc 2 n ∧ c ∣ x := by
  simp only [cone, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨m, ⟨hm1, hmn⟩, rfl⟩
    refine ⟨⟨by nlinarith, ?_⟩, dvd_mul_left c m⟩
    exact le_trans (Nat.mul_le_mul_right c hmn) (Nat.div_mul_le_self n c)
  · rintro ⟨⟨hx2, hxn⟩, m, rfl⟩
    refine ⟨m, ⟨?_, ?_⟩, mul_comm m c⟩
    · by_contra hm0
      have hm_eq : m = 0 := by omega
      subst hm_eq
      omega
    · exact Nat.le_div_iff_mul_le (by omega) |>.mpr (by linarith)

lemma card_cone {n c : ℕ} (hc : 0 < c) : (cone n c).card = n / c := by
  unfold cone
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b hab
    exact Nat.mul_right_cancel hc hab

/-- A depth-`r` tree of disjoint multiple-cones with uniform level bounds `Kmin, Mmax`. -/
structure BlockTree (n r : ℕ) where
  hr : 0 < r
  C : Fin r → Finset ℕ
  Kmin : Fin r → ℕ
  Mmax : Fin r → ℕ
  subset_Icc : ∀ ℓ, C ℓ ⊆ Finset.Icc 2 n
  Kmin_pos : ∀ ℓ, 0 < Kmin ℓ
  cone_bounds : ∀ ℓ, ∀ c ∈ C ℓ, Kmin ℓ ≤ n / c ∧ n / c ≤ Mmax ℓ
  disj : ∀ ℓ, ∀ c₁ ∈ C ℓ, ∀ c₂ ∈ C ℓ, ∀ x ∈ Finset.Icc 2 n, c₁ ∣ x → c₂ ∣ x → c₁ = c₂
  nested : ∀ (ℓ : ℕ) (h : ℓ + 1 < r), ∀ c ∈ C ⟨ℓ + 1, h⟩,
    ∃ p ∈ C ⟨ℓ, Nat.lt_trans (Nat.lt_succ_self ℓ) h⟩, p ∣ c ∧ p < c

/-- Priority-max Shortener strategy for a `BlockTree`: pick the smallest level `ℓ` with a legal move
in `T.C ℓ`, and among legal moves in `T.C ℓ` pick one maximizing `n / c`. -/
def blockStrategy {n r : ℕ} (T : BlockTree n r) (p : GamePos n) : ℕ :=
  open scoped Classical in
  if h : ∃ ℓ : ℕ, ∃ hℓ : ℓ < r, ((T.C ⟨ℓ, hℓ⟩) ∩ legalMoves p).Nonempty then
    let ℓ := Nat.find h
    let hspec := Nat.find_spec h
    let hℓ : ℓ < r := hspec.1
    let hne : ((T.C ⟨ℓ, hℓ⟩) ∩ legalMoves p).Nonempty := hspec.2
    Classical.choose (((T.C ⟨ℓ, hℓ⟩) ∩ legalMoves p).exists_max_image (fun c => n / c) hne)
  else if hne : (legalMoves p).Nonempty then
    hne.choose
  else
    0

lemma blockStrategy_mem_legal {n r : ℕ} (T : BlockTree n r) (p : GamePos n)
    (hne : (legalMoves p).Nonempty) :
    blockStrategy T p ∈ legalMoves p := by
  classical
  unfold blockStrategy
  split_ifs with h
  · let ℓ := Nat.find h
    let hspec := Nat.find_spec h
    have hmem := (Classical.choose_spec
      (((T.C ⟨ℓ, hspec.1⟩) ∩ legalMoves p).exists_max_image (fun c => n / c) hspec.2)).1
    exact (Finset.mem_inter.mp hmem).2
  · exact hne.choose_spec

lemma blockStrategy_spec {n r : ℕ} (T : BlockTree n r) (p : GamePos n) (ℓ : Fin r)
    {c : ℕ} (hcC : c ∈ T.C ℓ) (hcL : c ∈ legalMoves p) :
    (∃ j : Fin r, j < ℓ ∧ blockStrategy T p ∈ T.C j) ∨
    (blockStrategy T p ∈ T.C ℓ ∧ n / c ≤ n / blockStrategy T p) := by
  classical
  have hex : ∃ k : ℕ, ∃ hk : k < r, ((T.C ⟨k, hk⟩) ∩ legalMoves p).Nonempty :=
    ⟨ℓ.val, ℓ.isLt, ⟨c, Finset.mem_inter.mpr ⟨hcC, hcL⟩⟩⟩
  have hbs : blockStrategy T p =
      Classical.choose (((T.C ⟨Nat.find hex, (Nat.find_spec hex).1⟩) ∩ legalMoves p).exists_max_image
        (fun x => n / x) (Nat.find_spec hex).2) := by
    simp [blockStrategy, hex]
  set k := Nat.find hex
  set hk : k < r := (Nat.find_spec hex).1
  have hspec := Classical.choose_spec
    (((T.C ⟨k, hk⟩) ∩ legalMoves p).exists_max_image (fun x => n / x) (Nat.find_spec hex).2)
  rw [← hbs] at hspec
  have hmemC : blockStrategy T p ∈ T.C ⟨k, hk⟩ := (Finset.mem_inter.mp hspec.1).1
  have hk_le : k ≤ ℓ.val := Nat.find_min' hex ⟨ℓ.isLt, ⟨c, Finset.mem_inter.mpr ⟨hcC, hcL⟩⟩⟩
  rcases lt_or_eq_of_le hk_le with hlt | heq
  · left
    exact ⟨⟨k, hk⟩, hlt, hmemC⟩
  · right
    have hfin : (⟨k, hk⟩ : Fin r) = ℓ := Fin.ext heq
    rw [hfin] at hmemC
    have hmax := hspec.2 c (by
      rw [hfin]
      exact Finset.mem_inter.mpr ⟨hcC, hcL⟩)
    exact ⟨hmemC, hmax⟩

lemma BlockTree.ancestor {n r : ℕ} (T : BlockTree n r) :
    ∀ (d : ℕ) (ℓ : Fin r) (h : ℓ.val + d < r) (c : ℕ),
      c ∈ T.C ⟨ℓ.val + d, h⟩ →
      ∃ p ∈ T.C ℓ, p ∣ c ∧ (0 < d → p < c) := by
  intro d
  induction d with
  | zero =>
    intro ℓ h c hc
    refine ⟨c, hc, dvd_rfl, fun h0 => (lt_irrefl 0 h0).elim⟩
  | succ d ih =>
    intro ℓ h c hc
    have hlt : ℓ.val + d < r := by omega
    obtain ⟨q, hqC, hqdvd, hqlt⟩ := T.nested (ℓ.val + d) h c hc
    obtain ⟨p, hpC, hpdvd, hplt⟩ := ih ℓ hlt q hqC
    refine ⟨p, hpC, dvd_trans hpdvd hqdvd, fun _ => ?_⟩
    by_cases hd0 : d = 0
    · subst hd0
      have hpq : p = q := by
        have hq2 := (Finset.mem_Icc.mp (T.subset_Icc _ hqC)).1
        exact T.disj ℓ p hpC q hqC q (T.subset_Icc _ hqC) hpdvd dvd_rfl
      rw [hpq]
      exact hqlt
    · exact lt_trans (hplt (Nat.pos_of_ne_zero hd0)) hqlt

lemma BlockTree.sum_cone_le_n {n r : ℕ} (T : BlockTree n r) (ℓ : Fin r)
    {A : Finset ℕ} (hA : A ⊆ T.C ℓ) :
    ∑ c ∈ A, (n / c) ≤ n := by
  have hdisj : (A : Set ℕ).PairwiseDisjoint (cone n) := by
    intro c₁ hc₁ c₂ hc₂ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have hc₁' : 2 ≤ c₁ := (Finset.mem_Icc.mp (T.subset_Icc ℓ (hA hc₁))).1
    have hc₂' : 2 ≤ c₂ := (Finset.mem_Icc.mp (T.subset_Icc ℓ (hA hc₂))).1
    rw [mem_cone_iff hc₁'] at hx₁
    rw [mem_cone_iff hc₂'] at hx₂
    exact hne (T.disj ℓ c₁ (hA hc₁) c₂ (hA hc₂) x hx₁.1 hx₁.2 hx₂.2)
  have hsub : A.biUnion (cone n) ⊆ Finset.Icc 2 n := by
    intro x hx
    obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.mp hx
    have hc2 : 2 ≤ c := (Finset.mem_Icc.mp (T.subset_Icc ℓ (hA hc))).1
    exact ((mem_cone_iff hc2).mp hxc).1
  calc ∑ c ∈ A, (n / c)
      = ∑ c ∈ A, (cone n c).card := by
        refine Finset.sum_congr rfl fun c hc => ?_
        have hc2 : 2 ≤ c := (Finset.mem_Icc.mp (T.subset_Icc ℓ (hA hc))).1
        exact (card_cone (by omega)).symm
    _ = (A.biUnion (cone n)).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (Finset.Icc 2 n).card := Finset.card_le_card hsub
    _ ≤ n := by
        simp only [Nat.card_Icc]
        omega

section TerminalAnalysis

variable {n r : ℕ} (T : BlockTree n r) (hist : List ℕ)

private def sIdx (ℓ : Fin r) : Finset (Fin hist.length) :=
  Finset.univ.filter (fun i => i.val % 2 = 1 ∧ hist[i] ∈ T.C ℓ)

private def sSet (ℓ : Fin r) : Finset ℕ :=
  (sIdx T hist ℓ).image (fun i => hist[i])

private def uSet (ℓ : Fin r) : Finset ℕ :=
  (T.C ℓ).filter (fun c => c ∉ sSet T hist ℓ ∧ ∀ a ∈ hist.toFinset, a ∣ c → a = c)

private lemma sSet_subset_C (ℓ : Fin r) : sSet T hist ℓ ⊆ T.C ℓ := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  exact (Finset.mem_filter.mp hi).2.2

private lemma sSet_subset_A (ℓ : Fin r) : sSet T hist ℓ ⊆ hist.toFinset := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  exact List.mem_toFinset.mpr (List.getElem_mem i.isLt)

private lemma sSet_card_eq (hnd : hist.Nodup) (ℓ : Fin r) :
    (sSet T hist ℓ).card = (sIdx T hist ℓ).card := by
  unfold sSet
  rw [Finset.card_image_of_injective]
  intro i j hij
  exact Fin.ext ((hnd.getElem_inj_iff).mp hij)

private lemma exists_mult_of_uSet
    (hg : GoodHist n (blockStrategy T) hist)
    (hterm : legalMoves (posAfter n hist) = ∅)
    (ℓ : Fin r) {c : ℕ} (hcU : c ∈ uSet T hist ℓ) :
    ∃ i : Fin hist.length, c ∣ hist[i] := by
  have hcC : c ∈ T.C ℓ := (Finset.mem_filter.mp hcU).1
  have hcS : c ∉ sSet T hist ℓ := (Finset.mem_filter.mp hcU).2.1
  have hcA : ∀ a ∈ hist.toFinset, a ∣ c → a = c := (Finset.mem_filter.mp hcU).2.2
  by_cases hmem : c ∈ hist.toFinset
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hmem)
    exact ⟨⟨i, hi.1⟩, hi.2 ▸ dvd_rfl⟩
  · have hcpool : c ∈ (posAfter n hist).pool :=
      Finset.mem_sdiff.mpr ⟨T.subset_Icc ℓ hcC, hmem⟩
    have hnot : c ∉ legalMoves (posAfter n hist) := by simp [hterm]
    rw [mem_legalMoves, not_and] at hnot
    have hnotprim := hnot hcpool
    have hprim := hg.isPrimitive (blockStrategy_mem_legal T)
    have hsub : insert c hist.toFinset ⊆ Finset.Icc 2 n :=
      Finset.insert_subset_iff.mpr ⟨T.subset_Icc ℓ hcC, hprim.1⟩
    unfold IsPrimitive at hnotprim
    push Not at hnotprim
    obtain ⟨a, ha, b, hb, hab, hdvd⟩ := hnotprim hsub
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · have hb' : b ∈ hist.toFinset := by
        rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact (hab rfl).elim
        · exact hb'
      obtain ⟨i, hi⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hb')
      exact ⟨⟨i, hi.1⟩, hi.2 ▸ hdvd⟩
    · rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact (hab (hcA a ha' hdvd)).elim
      · exact (hprim.2 a ha' b hb' hab hdvd).elim

private lemma legalMoves_take_of_uSet
    (hg : GoodHist n (blockStrategy T) hist)
    (ℓ : Fin r) {c : ℕ} (hcU : c ∈ uSet T hist ℓ)
    (k : ℕ) (hk : ∀ j < k, (hj : j < hist.length) → ¬ c ∣ hist[j]) :
    c ∈ legalMoves (posAfter n (hist.take k)) := by
  have hcC : c ∈ T.C ℓ := (Finset.mem_filter.mp hcU).1
  have hcA : ∀ a ∈ hist.toFinset, a ∣ c → a = c := (Finset.mem_filter.mp hcU).2.2
  have htake_sub : (hist.take k).toFinset ⊆ hist.toFinset := by
    intro a ha
    exact List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp ha))
  have hc_not : c ∉ (hist.take k).toFinset := by
    intro hmem
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hmem)
    rw [List.length_take] at hj
    have hj1 : j < k := lt_of_lt_of_le hj (min_le_left _ _)
    have hj2 : j < hist.length := lt_of_lt_of_le hj (min_le_right _ _)
    rw [List.getElem_take] at hjeq
    exact hk j hj1 hj2 (hjeq ▸ dvd_rfl)
  rw [mem_legalMoves]
  refine ⟨Finset.mem_sdiff.mpr ⟨T.subset_Icc ℓ hcC, hc_not⟩, ?_⟩
  have hprim := hg.isPrimitive (blockStrategy_mem_legal T)
  refine ⟨Finset.insert_subset_iff.mpr ⟨T.subset_Icc ℓ hcC, Finset.Subset.trans htake_sub hprim.1⟩, ?_⟩
  intro a ha b hb hab hdvd
  rcases Finset.mem_insert.mp ha with rfl | ha'
  · have hb' : b ∈ (hist.take k).toFinset := by
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact (hab rfl).elim
      · exact hb'
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hb')
    rw [List.length_take] at hj
    have hj1 : j < k := lt_of_lt_of_le hj (min_le_left _ _)
    have hj2 : j < hist.length := lt_of_lt_of_le hj (min_le_right _ _)
    rw [List.getElem_take] at hjeq
    exact hk j hj1 hj2 (hjeq ▸ hdvd)
  · rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact hab (hcA a (htake_sub ha') hdvd)
    · exact hprim.2 a (htake_sub ha') b (htake_sub hb') hab hdvd

private lemma charging_sum_le
    (hg : GoodHist n (blockStrategy T) hist)
    (hterm : legalMoves (posAfter n hist) = ∅)
    (ℓ : Fin r) :
    ∑ c ∈ uSet T hist ℓ, (n / c) ≤
      (1 + ∑ j ∈ Finset.univ.filter (· < ℓ), (sSet T hist j).card) * T.Mmax ℓ +
      ∑ s ∈ sSet T hist ℓ, (n / s) := by
  classical
  have hnd := hg.nodup (blockStrategy_mem_legal T)
  have hprim := hg.isPrimitive (blockStrategy_mem_legal T)
  let multIdxs : ℕ → Finset (Fin hist.length) :=
    fun c => Finset.univ.filter (fun i => c ∣ hist[i])
  have hne_mult : ∀ c ∈ uSet T hist ℓ, (multIdxs c).Nonempty := by
    intro c hcU
    obtain ⟨i, hi⟩ := exists_mult_of_uSet T hist hg hterm ℓ hcU
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let firstMult : ∀ c ∈ uSet T hist ℓ, Fin hist.length :=
    fun c hcU => (multIdxs c).min' (hne_mult c hcU)
  have firstMult_dvd : ∀ c (hcU : c ∈ uSet T hist ℓ), c ∣ hist[firstMult c hcU] := by
    intro c hcU
    exact (Finset.mem_filter.mp (Finset.min'_mem _ (hne_mult c hcU))).2
  have firstMult_min : ∀ c (hcU : c ∈ uSet T hist ℓ),
      ∀ j < (firstMult c hcU).val, (hj : j < hist.length) → ¬ c ∣ hist[j] := by
    intro c hcU j hj hjl hdvd
    have hmemf : (⟨j, hjl⟩ : Fin hist.length) ∈ multIdxs c :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdvd⟩
    have hle := Finset.min'_le (multIdxs c) ⟨j, hjl⟩ hmemf
    exact Nat.not_lt.mpr hle hj
  have firstMult_inj : ∀ c₁ (hc₁ : c₁ ∈ uSet T hist ℓ) c₂ (hc₂ : c₂ ∈ uSet T hist ℓ),
      firstMult c₁ hc₁ = firstMult c₂ hc₂ → c₁ = c₂ := by
    intro c₁ hc₁ c₂ hc₂ heq
    have hval : hist[firstMult c₁ hc₁] = hist[firstMult c₂ hc₂] :=
      congrArg (fun idx : Fin hist.length => hist[idx]) heq
    have hd₁ : c₁ ∣ hist[firstMult c₂ hc₂] := hval ▸ firstMult_dvd c₁ hc₁
    have hd₂ := firstMult_dvd c₂ hc₂
    have hmem : hist[firstMult c₂ hc₂] ∈ Finset.Icc 2 n :=
      hprim.1 (List.mem_toFinset.mpr (List.getElem_mem _))
    exact T.disj ℓ c₁ (Finset.mem_filter.mp hc₁).1 c₂ (Finset.mem_filter.mp hc₂).1
      _ hmem hd₁ hd₂
  have firstMult_even : ∀ c (hcU : c ∈ uSet T hist ℓ), (firstMult c hcU).val % 2 = 0 := by
    intro c hcU
    by_contra hne_even
    have hodd : (firstMult c hcU).val % 2 = 1 := by omega
    have hleg := legalMoves_take_of_uSet T hist hg ℓ hcU _ (firstMult_min c hcU)
    obtain ⟨hs_eq, _⟩ := hg.step_odd (firstMult c hcU).val (firstMult c hcU).isLt hodd
    have hcC : c ∈ T.C ℓ := (Finset.mem_filter.mp hcU).1
    have hspec := blockStrategy_spec T (posAfter n (hist.take (firstMult c hcU).val)) ℓ hcC hleg
    rw [← hs_eq] at hspec
    rcases hspec with ⟨j, hjlt, hsC⟩ | ⟨hsC, _⟩
    · have hj_lt : j.val < ℓ.val := hjlt
      have hdiff : j.val + (ℓ.val - j.val) < r := by
        have := ℓ.isLt
        omega
      have hcC' : c ∈ T.C ⟨j.val + (ℓ.val - j.val), hdiff⟩ := by
        have hfin : (⟨j.val + (ℓ.val - j.val), hdiff⟩ : Fin r) = ℓ := Fin.ext (by dsimp; omega)
        rw [hfin]
        exact hcC
      obtain ⟨p, hpC, hpdvd, hplt⟩ := T.ancestor (ℓ.val - j.val) j hdiff c hcC'
      have hplt' : p < c := hplt (by omega)
      have hps : p ∣ hist[firstMult c hcU] := dvd_trans hpdvd (firstMult_dvd c hcU)
      have hmem : hist[firstMult c hcU] ∈ Finset.Icc 2 n :=
        hprim.1 (List.mem_toFinset.mpr (List.getElem_mem _))
      have hpeq : p = hist[firstMult c hcU] := T.disj j p hpC _ hsC _ hmem hps dvd_rfl
      have hcle : c ≤ hist[firstMult c hcU] := by
        have hspos : 0 < hist[firstMult c hcU] := by
          have := (Finset.mem_Icc.mp hmem).1; omega
        exact Nat.le_of_dvd hspos (firstMult_dvd c hcU)
      omega
    · have hmem : hist[firstMult c hcU] ∈ Finset.Icc 2 n :=
        hprim.1 (List.mem_toFinset.mpr (List.getElem_mem _))
      have hceq : c = hist[firstMult c hcU] :=
        T.disj ℓ c hcC _ hsC _ hmem (firstMult_dvd c hcU) dvd_rfl
      have hcS : c ∈ sSet T hist ℓ := by
        refine Finset.mem_image.mpr ⟨firstMult c hcU, ?_, hceq.symm⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hodd, hceq ▸ hcC⟩
      exact (Finset.mem_filter.mp hcU).2.1 hcS
  -- Classify each c ∈ uSet into U₀, U_lt, U_eq
  let key : ℕ → ℕ := fun c =>
    if hcU : c ∈ uSet T hist ℓ then
      if (firstMult c hcU).val = 0 then 0
      else if ∃ j < ℓ, hist[(firstMult c hcU).val - 1]'(by omega) ∈ T.C j then 1
      else 2
    else 3
  let U0 := (uSet T hist ℓ).filter (fun c => key c = 0)
  let Ult := (uSet T hist ℓ).filter (fun c => key c = 1)
  let Ueq := (uSet T hist ℓ).filter (fun c => key c = 2)
  have hU_sub : uSet T hist ℓ ⊆ U0 ∪ Ult ∪ Ueq := by
    intro c hcU
    simp only [Finset.mem_union, Finset.mem_filter, U0, Ult, Ueq, key, hcU, dif_pos]
    split_ifs <;> simp
  have hU0_sum : ∑ c ∈ U0, (n / c) ≤ T.Mmax ℓ := by
    have hcard0 : U0.card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro c₁ hc₁ c₂ hc₂
      have hc₁U : c₁ ∈ uSet T hist ℓ := (Finset.mem_filter.mp hc₁).1
      have hc₂U : c₂ ∈ uSet T hist ℓ := (Finset.mem_filter.mp hc₂).1
      have h1 : (firstMult c₁ hc₁U).val = 0 := by
        have hk0 := (Finset.mem_filter.mp hc₁).2
        simp only [key, hc₁U, dif_pos] at hk0
        split_ifs at hk0 with h0
        exact h0
      have h2 : (firstMult c₂ hc₂U).val = 0 := by
        have hk0 := (Finset.mem_filter.mp hc₂).2
        simp only [key, hc₂U, dif_pos] at hk0
        split_ifs at hk0 with h0
        exact h0
      exact firstMult_inj c₁ hc₁U c₂ hc₂U (Fin.ext (h1.trans h2.symm))
    calc ∑ c ∈ U0, (n / c)
        ≤ ∑ _ ∈ U0, T.Mmax ℓ := Finset.sum_le_sum fun c hc =>
          (T.cone_bounds ℓ c (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1).2
      _ = U0.card * T.Mmax ℓ := by simp
      _ ≤ 1 * T.Mmax ℓ := Nat.mul_le_mul_right _ hcard0
      _ = T.Mmax ℓ := one_mul _
  -- Helper: for any c ∈ uSet with (firstMult c).val > 0, its predecessor k = idx - 1 is odd and satisfies blockStrategy_spec
  have hpred_spec : ∀ c (hcU : c ∈ uSet T hist ℓ), 0 < (firstMult c hcU).val →
      let k := (firstMult c hcU).val - 1
      ∃ hk : k < hist.length, k % 2 = 1 ∧
        ((∃ j < ℓ, hist[k]'hk ∈ T.C j) ∨
         (hist[k]'hk ∈ T.C ℓ ∧ n / c ≤ n / hist[k]'hk)) := by
    intro c hcU hpos
    have hev := firstMult_even c hcU
    have hk : (firstMult c hcU).val - 1 < hist.length := by omega
    have hkodd : ((firstMult c hcU).val - 1) % 2 = 1 := by omega
    have hleg := legalMoves_take_of_uSet T hist hg ℓ hcU ((firstMult c hcU).val - 1) (fun j hj hjl =>
      firstMult_min c hcU j (by omega) hjl)
    obtain ⟨hs_eq, _⟩ := hg.step_odd ((firstMult c hcU).val - 1) hk hkodd
    have hspec := blockStrategy_spec T (posAfter n (hist.take ((firstMult c hcU).val - 1))) ℓ
      (Finset.mem_filter.mp hcU).1 hleg
    rw [← hs_eq] at hspec
    exact ⟨hk, hkodd, hspec⟩
  have hUlt_sum : ∑ c ∈ Ult, (n / c) ≤
      (∑ j ∈ Finset.univ.filter (· < ℓ), (sSet T hist j).card) * T.Mmax ℓ := by
    have hcard_lt : Ult.card ≤ ∑ j ∈ Finset.univ.filter (· < ℓ), (sSet T hist j).card := by
      have himg : (Ult.image (fun c =>
          if hcU : c ∈ uSet T hist ℓ then (firstMult c hcU).val - 1 else 0)).card = Ult.card := by
        rw [Finset.card_image_of_injOn]
        intro c₁ hc₁ c₂ hc₂ heq
        have hc₁U := (Finset.mem_filter.mp hc₁).1
        have hc₂U := (Finset.mem_filter.mp hc₂).1
        have hpos₁ : 0 < (firstMult c₁ hc₁U).val := by
          have hk1 := (Finset.mem_filter.mp hc₁).2
          simp only [key, hc₁U, dif_pos] at hk1
          split_ifs at hk1 with h0 <;> omega
        have hpos₂ : 0 < (firstMult c₂ hc₂U).val := by
          have hk1 := (Finset.mem_filter.mp hc₂).2
          simp only [key, hc₂U, dif_pos] at hk1
          split_ifs at hk1 with h0 <;> omega
        simp only [hc₁U, hc₂U, dif_pos] at heq
        exact firstMult_inj c₁ hc₁U c₂ hc₂U (Fin.ext (by omega))
      rw [← himg]
      let target : Finset ℕ := (Finset.univ.filter (· < ℓ)).biUnion
        (fun j => (sIdx T hist j).image Fin.val)
      have hsub_t : Ult.image (fun c =>
          if hcU : c ∈ uSet T hist ℓ then (firstMult c hcU).val - 1 else 0) ⊆ target := by
        intro m hm
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hm
        have hcU := (Finset.mem_filter.mp hc).1
        have hk1 := (Finset.mem_filter.mp hc).2
        simp only [key, hcU, dif_pos] at hk1
        by_cases h0 : (firstMult c hcU).val = 0
        · simp [h0] at hk1
        · have h1 : ∃ j < ℓ, hist[(firstMult c hcU).val - 1]'(by
              have := (firstMult c hcU).isLt; omega) ∈ T.C j := by
            by_contra hnot
            simp [h0, hnot] at hk1
          have hev := firstMult_even c hcU
          have hk_lt : (firstMult c hcU).val - 1 < hist.length := by
            have := (firstMult c hcU).isLt; omega
          have hkodd : ((firstMult c hcU).val - 1) % 2 = 1 := by omega
          obtain ⟨j, hjlt, hjC⟩ := h1
          simp only [target, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_image, sIdx]
          refine ⟨j, hjlt, ⟨(firstMult c hcU).val - 1, hk_lt⟩, ⟨hkodd, hjC⟩, ?_⟩
          simp [hcU]
      calc (Ult.image _).card
          ≤ target.card := Finset.card_le_card hsub_t
        _ ≤ ∑ j ∈ Finset.univ.filter (· < ℓ), ((sIdx T hist j).image Fin.val).card :=
            Finset.card_biUnion_le
        _ = ∑ j ∈ Finset.univ.filter (· < ℓ), (sSet T hist j).card := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.card_image_of_injective _ Fin.val_injective, sSet_card_eq T hist hnd j]
    calc ∑ c ∈ Ult, (n / c)
        ≤ ∑ _ ∈ Ult, T.Mmax ℓ := Finset.sum_le_sum fun c hc =>
          (T.cone_bounds ℓ c (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1).2
      _ = Ult.card * T.Mmax ℓ := by simp
      _ ≤ (∑ j ∈ Finset.univ.filter (· < ℓ), (sSet T hist j).card) * T.Mmax ℓ :=
          Nat.mul_le_mul_right _ hcard_lt
  have hUeq_sum : ∑ c ∈ Ueq, (n / c) ≤ ∑ s ∈ sSet T hist ℓ, (n / s) := by
    let mapS : ℕ → ℕ := fun c =>
      if hcU : c ∈ uSet T hist ℓ then
        hist[(firstMult c hcU).val - 1]'(by
          have := (firstMult c hcU).isLt; omega)
      else 0
    have hmap_inj : Set.InjOn mapS Ueq := by
      intro c₁ hc₁ c₂ hc₂ heq
      have hc₁U := (Finset.mem_filter.mp hc₁).1
      have hc₂U := (Finset.mem_filter.mp hc₂).1
      have hpos₁ : 0 < (firstMult c₁ hc₁U).val := by
        have hk2 := (Finset.mem_filter.mp hc₁).2
        simp only [key, hc₁U, dif_pos] at hk2
        split_ifs at hk2 <;> omega
      have hpos₂ : 0 < (firstMult c₂ hc₂U).val := by
        have hk2 := (Finset.mem_filter.mp hc₂).2
        simp only [key, hc₂U, dif_pos] at hk2
        split_ifs at hk2 <;> omega
      simp only [mapS, hc₁U, hc₂U, dif_pos] at heq
      have hidx_eq := (hnd.getElem_inj_iff).mp heq
      exact firstMult_inj c₁ hc₁U c₂ hc₂U (Fin.ext (by omega))
    have hmap_sub : Ueq.image mapS ⊆ sSet T hist ℓ := by
      intro s hs
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hs
      have hcU := (Finset.mem_filter.mp hc).1
      have hk2 := (Finset.mem_filter.mp hc).2
      simp only [key, hcU, dif_pos] at hk2
      have h0 : (firstMult c hcU).val ≠ 0 := by
        intro hz
        rw [if_pos hz] at hk2
        omega
      have h1 : ¬ ∃ j < ℓ, hist[(firstMult c hcU).val - 1]'(by
          have := (firstMult c hcU).isLt; omega) ∈ T.C j := by
        intro hex
        rw [if_neg h0, if_pos hex] at hk2
        omega
      have hpos : 0 < (firstMult c hcU).val := Nat.pos_of_ne_zero h0
      obtain ⟨hk_lt, hkodd, hspec⟩ := hpred_spec c hcU hpos
      rcases hspec with hbad | ⟨hsC, _⟩
      · exact (h1 hbad).elim
      · simp only [mapS, hcU, dif_pos, sSet, Finset.mem_image, sIdx, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨⟨(firstMult c hcU).val - 1, hk_lt⟩, ⟨hkodd, hsC⟩, rfl⟩
    have hle_each : ∀ c ∈ Ueq, n / c ≤ n / mapS c := by
      intro c hc
      have hcU := (Finset.mem_filter.mp hc).1
      have hk2 := (Finset.mem_filter.mp hc).2
      simp only [key, hcU, dif_pos] at hk2
      have h0 : (firstMult c hcU).val ≠ 0 := by
        intro hz
        rw [if_pos hz] at hk2
        omega
      have h1 : ¬ ∃ j < ℓ, hist[(firstMult c hcU).val - 1]'(by
          have := (firstMult c hcU).isLt; omega) ∈ T.C j := by
        intro hex
        rw [if_neg h0, if_pos hex] at hk2
        omega
      have hpos : 0 < (firstMult c hcU).val := Nat.pos_of_ne_zero h0
      obtain ⟨_, _, hspec⟩ := hpred_spec c hcU hpos
      rcases hspec with hbad | ⟨_, hle⟩
      · exact (h1 hbad).elim
      · simpa [mapS, hcU] using hle
    calc ∑ c ∈ Ueq, (n / c)
        ≤ ∑ c ∈ Ueq, (n / mapS c) := Finset.sum_le_sum hle_each
      _ = ∑ s ∈ Ueq.image mapS, (n / s) := (Finset.sum_image hmap_inj).symm
      _ ≤ ∑ s ∈ sSet T hist ℓ, (n / s) := Finset.sum_le_sum_of_subset hmap_sub
  have hunion12 := Finset.sum_union_inter (s₁ := U0 ∪ Ult) (s₂ := Ueq) (f := fun c => n / c)
  have hunion01 := Finset.sum_union_inter (s₁ := U0) (s₂ := Ult) (f := fun c => n / c)
  calc ∑ c ∈ uSet T hist ℓ, (n / c)
      ≤ ∑ c ∈ U0 ∪ Ult ∪ Ueq, (n / c) := Finset.sum_le_sum_of_subset hU_sub
    _ ≤ (∑ c ∈ U0, (n / c) + ∑ c ∈ Ult, (n / c)) + ∑ c ∈ Ueq, (n / c) := by omega
    _ ≤ (T.Mmax ℓ + (∑ j ∈ Finset.univ.filter (· < ℓ), (sSet T hist j).card) * T.Mmax ℓ) +
        ∑ s ∈ sSet T hist ℓ, (n / s) := add_le_add (add_le_add hU0_sum hUlt_sum) hUeq_sum
    _ = (1 + ∑ j ∈ Finset.univ.filter (· < ℓ), (sSet T hist j).card) * T.Mmax ℓ +
        ∑ s ∈ sSet T hist ℓ, (n / s) := by ring

private lemma nesting_sum_le
    (hg : GoodHist n (blockStrategy T) hist) :
    (∑ c ∈ sSet T hist ⟨0, T.hr⟩, (n / c) + ∑ c ∈ uSet T hist ⟨0, T.hr⟩, (n / c) ≤ n) ∧
    (∀ (m : ℕ) (hm : m + 1 < r),
      ∑ c ∈ sSet T hist ⟨m + 1, hm⟩, (n / c) + ∑ c ∈ uSet T hist ⟨m + 1, hm⟩, (n / c) ≤
      ∑ p ∈ uSet T hist ⟨m, Nat.lt_trans (Nat.lt_succ_self m) hm⟩, (n / p)) := by
  have hprim := hg.isPrimitive (blockStrategy_mem_legal T)
  constructor
  · have hdisj : Disjoint (sSet T hist ⟨0, T.hr⟩) (uSet T hist ⟨0, T.hr⟩) := by
      rw [Finset.disjoint_left]
      intro c hcS hcU
      exact (Finset.mem_filter.mp hcU).2.1 hcS
    rw [← Finset.sum_union hdisj]
    exact T.sum_cone_le_n ⟨0, T.hr⟩ (Finset.union_subset (sSet_subset_C T hist _)
      (Finset.filter_subset _ _))
  · intro m hm
    let ℓ_next : Fin r := ⟨m + 1, hm⟩
    let ℓ_prev : Fin r := ⟨m, Nat.lt_trans (Nat.lt_succ_self m) hm⟩
    have hdisj : Disjoint (sSet T hist ℓ_next) (uSet T hist ℓ_next) := by
      rw [Finset.disjoint_left]
      intro c hcS hcU
      exact (Finset.mem_filter.mp hcU).2.1 hcS
    rw [← Finset.sum_union hdisj]
    have hcones_disj : ((sSet T hist ℓ_next ∪ uSet T hist ℓ_next : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (cone n) := by
      intro c₁ hc₁ c₂ hc₂ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      have hc₁C : c₁ ∈ T.C ℓ_next :=
        (Finset.union_subset (sSet_subset_C T hist _) (Finset.filter_subset _ _)) hc₁
      have hc₂C : c₂ ∈ T.C ℓ_next :=
        (Finset.union_subset (sSet_subset_C T hist _) (Finset.filter_subset _ _)) hc₂
      rw [mem_cone_iff (Finset.mem_Icc.mp (T.subset_Icc ℓ_next hc₁C)).1] at hx₁
      rw [mem_cone_iff (Finset.mem_Icc.mp (T.subset_Icc ℓ_next hc₂C)).1] at hx₂
      exact hne (T.disj ℓ_next c₁ hc₁C c₂ hc₂C x hx₁.1 hx₁.2 hx₂.2)
    have hU_disj : (uSet T hist ℓ_prev : Set ℕ).PairwiseDisjoint (cone n) := by
      intro p₁ hp₁ p₂ hp₂ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      have hp₁C : p₁ ∈ T.C ℓ_prev := (Finset.mem_filter.mp hp₁).1
      have hp₂C : p₂ ∈ T.C ℓ_prev := (Finset.mem_filter.mp hp₂).1
      rw [mem_cone_iff (Finset.mem_Icc.mp (T.subset_Icc ℓ_prev hp₁C)).1] at hx₁
      rw [mem_cone_iff (Finset.mem_Icc.mp (T.subset_Icc ℓ_prev hp₂C)).1] at hx₂
      exact hne (T.disj ℓ_prev p₁ hp₁C p₂ hp₂C x hx₁.1 hx₁.2 hx₂.2)
    have hsub_union : (sSet T hist ℓ_next ∪ uSet T hist ℓ_next).biUnion (cone n) ⊆
        (uSet T hist ℓ_prev).biUnion (cone n) := by
      intro x hx
      obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.mp hx
      have hcC : c ∈ T.C ℓ_next :=
        (Finset.union_subset (sSet_subset_C T hist _) (Finset.filter_subset _ _)) hc
      obtain ⟨p, hpC, hpdvd, hplt⟩ := T.nested m hm c hcC
      have hpU : p ∈ uSet T hist ℓ_prev := by
        refine Finset.mem_filter.mpr ⟨hpC, ?_, ?_⟩
        · intro hpS
          have hpA : p ∈ hist.toFinset := sSet_subset_A T hist ℓ_prev hpS
          rcases Finset.mem_union.mp hc with hcS | hcU
          · have hcA : c ∈ hist.toFinset := sSet_subset_A T hist ℓ_next hcS
            exact hprim.2 p hpA c hcA (ne_of_lt hplt) hpdvd
          · exact (ne_of_lt hplt) ((Finset.mem_filter.mp hcU).2.2 p hpA hpdvd)
        · intro a ha hadvd
          rcases Finset.mem_union.mp hc with hcS | hcU
          · have hcA : c ∈ hist.toFinset := sSet_subset_A T hist ℓ_next hcS
            by_cases hac : a = c
            · subst hac
              have : a < a := lt_of_le_of_lt (Nat.le_of_dvd (by
                have := (Finset.mem_Icc.mp (T.subset_Icc ℓ_prev hpC)).1; omega) hadvd) hplt
              exact (lt_irrefl _ this).elim
            · exact (hprim.2 a ha c hcA hac (dvd_trans hadvd hpdvd)).elim
          · have hac := (Finset.mem_filter.mp hcU).2.2 a ha (dvd_trans hadvd hpdvd)
            subst hac
            have : a < a := lt_of_le_of_lt (Nat.le_of_dvd (by
              have := (Finset.mem_Icc.mp (T.subset_Icc ℓ_prev hpC)).1; omega) hadvd) hplt
            exact (lt_irrefl _ this).elim
      refine Finset.mem_biUnion.mpr ⟨p, hpU, ?_⟩
      have hc2 : 2 ≤ c := (Finset.mem_Icc.mp (T.subset_Icc ℓ_next hcC)).1
      have hp2 : 2 ≤ p := (Finset.mem_Icc.mp (T.subset_Icc ℓ_prev hpC)).1
      rw [mem_cone_iff hc2] at hxc
      rw [mem_cone_iff hp2]
      exact ⟨hxc.1, dvd_trans hpdvd hxc.2⟩
    calc ∑ c ∈ sSet T hist ℓ_next ∪ uSet T hist ℓ_next, (n / c)
        = ∑ c ∈ sSet T hist ℓ_next ∪ uSet T hist ℓ_next, (cone n c).card := by
          refine Finset.sum_congr rfl fun c hc => ?_
          have hcC := (Finset.union_subset (sSet_subset_C T hist _) (Finset.filter_subset _ _)) hc
          exact (card_cone (by have := (Finset.mem_Icc.mp (T.subset_Icc ℓ_next hcC)).1; omega)).symm
      _ = ((sSet T hist ℓ_next ∪ uSet T hist ℓ_next).biUnion (cone n)).card :=
          (Finset.card_biUnion hcones_disj).symm
      _ ≤ ((uSet T hist ℓ_prev).biUnion (cone n)).card := Finset.card_le_card hsub_union
      _ = ∑ p ∈ uSet T hist ℓ_prev, (cone n p).card := Finset.card_biUnion hU_disj
      _ = ∑ p ∈ uSet T hist ℓ_prev, (n / p) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hpC := (Finset.mem_filter.mp hp).1
          exact card_cone (by have := (Finset.mem_Icc.mp (T.subset_Icc ℓ_prev hpC)).1; omega)

end TerminalAnalysis

theorem gameLength_le_of_blockTree {n r : ℕ} (T : BlockTree n r) :
    (L n : ℝ) ≤
      ((Finset.Icc 2 n \ (T.C ⟨r - 1, Nat.sub_lt T.hr Nat.one_pos⟩).biUnion (cone n)).card : ℝ) +
      (n : ℝ) / (2 : ℝ) ^ r +
      ∑ ℓ : Fin r, (1 + ∑ j ∈ Finset.univ.filter (· < ℓ), (n : ℝ) / (T.Kmin j : ℝ)) *
        (T.Mmax ℓ : ℝ) +
      (n : ℝ) / (T.Kmin ⟨r - 1, Nat.sub_lt T.hr Nat.one_pos⟩ : ℝ) := by
  let ℓ_last : Fin r := ⟨r - 1, Nat.sub_lt T.hr Nat.one_pos⟩
  let uncov : ℕ := (Finset.Icc 2 n \ (T.C ℓ_last).biUnion (cone n)).card
  let B_real : ℝ :=
    (uncov : ℝ) + (n : ℝ) / (2 : ℝ) ^ r +
    ∑ ℓ : Fin r, (1 + ∑ j ∈ Finset.univ.filter (· < ℓ), (n : ℝ) / (T.Kmin j : ℝ)) *
      (T.Mmax ℓ : ℝ) +
    (n : ℝ) / (T.Kmin ℓ_last : ℝ)
  have hB_nn : 0 ≤ B_real := by
    refine add_nonneg (add_nonneg (add_nonneg (Nat.cast_nonneg _) (by positivity)) ?_) (by positivity)
    exact Finset.sum_nonneg fun ℓ _ => mul_nonneg (add_nonneg zero_le_one
      (Finset.sum_nonneg fun j _ => by positivity)) (Nat.cast_nonneg _)
  have hL_floor : L n ≤ Nat.floor B_real := by
    refine L_le_of_strategy (blockStrategy T) (blockStrategy_mem_legal T) (Nat.floor B_real) ?_
    intro hist hg hterm
    refine Nat.le_floor ?_
    have hprim := hg.isPrimitive (blockStrategy_mem_legal T)
    have hS_le : ∀ j : Fin r, ((sSet T hist j).card : ℝ) ≤ (n : ℝ) / (T.Kmin j : ℝ) := by
      intro j
      have hmul : (sSet T hist j).card * T.Kmin j ≤ n := by
        calc (sSet T hist j).card * T.Kmin j
            = ∑ _ ∈ sSet T hist j, T.Kmin j := by simp
          _ ≤ ∑ s ∈ sSet T hist j, (n / s) := Finset.sum_le_sum fun s hs =>
              (T.cone_bounds j s (sSet_subset_C T hist j hs)).1
          _ ≤ n := T.sum_cone_le_n j (sSet_subset_C T hist j)
      have hKpos : (0 : ℝ) < (T.Kmin j : ℝ) := Nat.cast_pos.mpr (T.Kmin_pos j)
      rw [le_div_iff₀ hKpos]
      exact_mod_cast hmul
    have hA_sub : hist.toFinset ⊆
        (Finset.Icc 2 n \ (T.C ℓ_last).biUnion (cone n)) ∪
        ((uSet T hist ℓ_last).biUnion (cone n)) ∪
        (sSet T hist ℓ_last) := by
      intro a ha
      have haIcc : a ∈ Finset.Icc 2 n := hprim.1 ha
      by_cases hcov : a ∈ (T.C ℓ_last).biUnion (cone n)
      · obtain ⟨c, hcC, hac⟩ := Finset.mem_biUnion.mp hcov
        have hc2 : 2 ≤ c := (Finset.mem_Icc.mp (T.subset_Icc ℓ_last hcC)).1
        have hcdvd : c ∣ a := ((mem_cone_iff hc2).mp hac).2
        by_cases hcS : c ∈ sSet T hist ℓ_last
        · have hcA : c ∈ hist.toFinset := sSet_subset_A T hist ℓ_last hcS
          have hac_eq : a = c := by
            by_contra hne
            exact hprim.2 c hcA a ha (Ne.symm hne) hcdvd
          exact Finset.mem_union_right _ (hac_eq ▸ hcS)
        · by_cases hcU : c ∈ uSet T hist ℓ_last
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨c, hcU, hac⟩))
          · exfalso
            simp only [uSet, Finset.mem_filter, not_and] at hcU
            have hnotA := hcU hcC hcS
            push Not at hnotA
            obtain ⟨b, hbA, hbdvd, hbne⟩ := hnotA
            have hbc_lt : b < c := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hbdvd) hbne
            have hca_le : c ≤ a := Nat.le_of_dvd (by have := (Finset.mem_Icc.mp haIcc).1; omega) hcdvd
            exact hprim.2 b hbA a ha (ne_of_lt (lt_of_lt_of_le hbc_lt hca_le)) (dvd_trans hbdvd hcdvd)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨haIcc, hcov⟩))
    have hA_card : hist.toFinset.card ≤
        uncov + (∑ c ∈ uSet T hist ℓ_last, (n / c)) + (sSet T hist ℓ_last).card := by
      have hcard1 := Finset.card_le_card hA_sub
      have hcard2 := Finset.card_union_le
        ((Finset.Icc 2 n \ (T.C ℓ_last).biUnion (cone n)) ∪ (uSet T hist ℓ_last).biUnion (cone n))
        (sSet T hist ℓ_last)
      have hcard3 := Finset.card_union_le
        (Finset.Icc 2 n \ (T.C ℓ_last).biUnion (cone n))
        ((uSet T hist ℓ_last).biUnion (cone n))
      have hcard_bi : ((uSet T hist ℓ_last).biUnion (cone n)).card ≤
          ∑ c ∈ uSet T hist ℓ_last, (n / c) := by
        refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun c hc => ?_)
        have hc2 : 2 ≤ c := (Finset.mem_Icc.mp (T.subset_Icc ℓ_last (Finset.mem_filter.mp hc).1)).1
        rw [card_cone (by omega)]
      omega
    let E : Fin r → ℝ := fun ℓ =>
      (1 + ∑ j ∈ Finset.univ.filter (· < ℓ), (n : ℝ) / (T.Kmin j : ℝ)) * (T.Mmax ℓ : ℝ)
    let V : Fin r → ℝ := fun ℓ => ((∑ c ∈ uSet T hist ℓ, (n / c) : ℕ) : ℝ)
    let Svol : Fin r → ℝ := fun ℓ => ((∑ s ∈ sSet T hist ℓ, (n / s) : ℕ) : ℝ)
    have hE_nn : ∀ ℓ : Fin r, 0 ≤ E ℓ := fun ℓ =>
      mul_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun j _ => by positivity))
        (Nat.cast_nonneg _)
    have hcharg_real : ∀ ℓ : Fin r, V ℓ ≤ E ℓ + Svol ℓ := by
      intro ℓ
      have hc := charging_sum_le T hist hg hterm ℓ
      have hc_real : V ℓ ≤
          ((1 + ∑ j ∈ Finset.univ.filter (· < ℓ), (sSet T hist j).card) * T.Mmax ℓ +
            ∑ s ∈ sSet T hist ℓ, (n / s) : ℕ) := by
        dsimp only [V]
        exact_mod_cast hc
      have hmul : (((1 + ∑ j ∈ Finset.univ.filter (· < ℓ), (sSet T hist j).card) * T.Mmax ℓ : ℕ) : ℝ) ≤
          E ℓ := by
        push_cast
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        exact add_le_add le_rfl (Finset.sum_le_sum fun j _ => hS_le j)
      have hadd : (((1 + ∑ j ∈ Finset.univ.filter (· < ℓ), (sSet T hist j).card) * T.Mmax ℓ +
            ∑ s ∈ sSet T hist ℓ, (n / s) : ℕ) : ℝ) =
          (((1 + ∑ j ∈ Finset.univ.filter (· < ℓ), (sSet T hist j).card) * T.Mmax ℓ : ℕ) : ℝ) +
            Svol ℓ := by
        dsimp only [Svol]
        push_cast
        rfl
      rw [hadd] at hc_real
      exact le_trans hc_real (add_le_add hmul le_rfl)
    have hnest := nesting_sum_le T hist hg
    have hV_bound : ∀ (k : ℕ) (hk : k < r),
        V ⟨k, hk⟩ ≤
        (n : ℝ) / (2 : ℝ) ^ (k + 1) + ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val ≤ k), E j := by
      intro k
      induction k with
      | zero =>
        intro hk
        have hch := hcharg_real ⟨0, hk⟩
        have hn0 : Svol ⟨0, hk⟩ + V ⟨0, hk⟩ ≤ (n : ℝ) := by
          have : ((∑ c ∈ sSet T hist ⟨0, hk⟩, (n / c) +
              ∑ c ∈ uSet T hist ⟨0, hk⟩, (n / c) : ℕ) : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast hnest.1
          simpa [Svol, V, Nat.cast_add] using this
        have h2V : 2 * V ⟨0, hk⟩ ≤ (n : ℝ) + E ⟨0, hk⟩ := by linarith
        have hV0 : V ⟨0, hk⟩ ≤ (n : ℝ) / 2 + E ⟨0, hk⟩ / 2 := by linarith
        have hfilt : Finset.univ.filter (fun j : Fin r => j.val ≤ 0) = {⟨0, hk⟩} := by
          ext j
          simp [Fin.ext_iff]
        rw [hfilt, Finset.sum_singleton]
        have hE0 : 0 ≤ E ⟨0, hk⟩ := hE_nn ⟨0, hk⟩
        have hpow1 : (2 : ℝ) ^ (0 + 1) = 2 := by norm_num
        rw [hpow1]
        linarith
      | succ m ih =>
        intro hm
        have hm' : m < r := Nat.lt_trans (Nat.lt_succ_self m) hm
        have hih := ih hm'
        have hch := hcharg_real ⟨m + 1, hm⟩
        have hnm : Svol ⟨m + 1, hm⟩ + V ⟨m + 1, hm⟩ ≤ V ⟨m, hm'⟩ := by
          have : ((∑ c ∈ sSet T hist ⟨m + 1, hm⟩, (n / c) +
              ∑ c ∈ uSet T hist ⟨m + 1, hm⟩, (n / c) : ℕ) : ℝ) ≤ V ⟨m, hm'⟩ := by
            dsimp only [V]
            exact_mod_cast hnest.2 m hm
          simpa [Svol, V, Nat.cast_add] using this
        have h2V : 2 * V ⟨m + 1, hm⟩ ≤ V ⟨m, hm'⟩ + E ⟨m + 1, hm⟩ := by linarith
        have hV_half : V ⟨m + 1, hm⟩ ≤ V ⟨m, hm'⟩ / 2 + E ⟨m + 1, hm⟩ / 2 := by linarith
        have hsum_split : ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val ≤ m + 1), E j =
            (∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val ≤ m), E j) + E ⟨m + 1, hm⟩ := by
          have hdisj : Disjoint (Finset.univ.filter (fun j : Fin r => j.val ≤ m)) {⟨m + 1, hm⟩} := by
            simp [Finset.disjoint_singleton_right]
          have hun : Finset.univ.filter (fun j : Fin r => j.val ≤ m + 1) =
              Finset.univ.filter (fun j : Fin r => j.val ≤ m) ∪ {⟨m + 1, hm⟩} := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_singleton, Fin.ext_iff]
            omega
          rw [hun, Finset.sum_union hdisj, Finset.sum_singleton]
        have hsum_nn : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val ≤ m), E j :=
          Finset.sum_nonneg fun j _ => hE_nn j
        have hEm_nn : 0 ≤ E ⟨m + 1, hm⟩ := hE_nn ⟨m + 1, hm⟩
        have hpow : (n : ℝ) / (2 : ℝ) ^ (m + 1) / 2 = (n : ℝ) / (2 : ℝ) ^ (m + 1 + 1) := by
          rw [pow_succ]
          ring
        rw [hsum_split]
        linarith
    have hV_last := hV_bound (r - 1) (Nat.sub_lt T.hr Nat.one_pos)
    have hpow_eq : r - 1 + 1 = r := Nat.sub_add_cancel T.hr
    rw [hpow_eq] at hV_last
    have hfilt_all : Finset.univ.filter (fun j : Fin r => j.val ≤ r - 1) = Finset.univ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    rw [hfilt_all] at hV_last
    have hA_real : (hist.toFinset.card : ℝ) ≤
        (uncov : ℝ) + V ℓ_last + ((sSet T hist ℓ_last).card : ℝ) := by
      have : (hist.toFinset.card : ℝ) ≤
          ((uncov + (∑ c ∈ uSet T hist ℓ_last, (n / c)) + (sSet T hist ℓ_last).card : ℕ) : ℝ) := by
        exact_mod_cast hA_card
      simpa [V, Nat.cast_add] using this
    have hS_last := hS_le ℓ_last
    have hB_eq : B_real = (uncov : ℝ) + (n : ℝ) / (2 : ℝ) ^ r + (∑ ℓ : Fin r, E ℓ) +
        (n : ℝ) / (T.Kmin ℓ_last : ℝ) := rfl
    rw [hB_eq]
    linarith
  exact le_trans (Nat.cast_le.mpr hL_floor) (Nat.floor_le hB_nn)

/-! ## Section 4: Elementary Number Theory Toolkit -/

def IsSmooth (M y : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ y → p ≤ M

def IsRough (M y : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ y → M < p

def smoothPart (M y : ℕ) : ℕ :=
  ∏ p ∈ y.primeFactors.filter (· ≤ M), p ^ (y.factorization p)

def roughPart (M y : ℕ) : ℕ :=
  ∏ p ∈ y.primeFactors.filter (M < ·), p ^ (y.factorization p)

lemma smoothPart_pos (M y : ℕ) : 0 < smoothPart M y := by
  unfold smoothPart
  refine Finset.prod_pos fun p hp => ?_
  have hp' := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  exact pow_pos hp'.pos _

lemma roughPart_pos (M y : ℕ) : 0 < roughPart M y := by
  unfold roughPart
  refine Finset.prod_pos fun p hp => ?_
  have hp' := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  exact pow_pos hp'.pos _

lemma smoothPart_mul_roughPart {M y : ℕ} (hy : y ≠ 0) :
    smoothPart M y * roughPart M y = y := by
  unfold smoothPart roughPart
  have hnot : (y.primeFactors.filter fun p => ¬ p ≤ M) = y.primeFactors.filter (M < ·) := by
    ext p
    simp [not_le]
  rw [← hnot, Finset.prod_filter_mul_prod_filter_not]
  have hsupp : y.primeFactors = y.factorization.support := (Nat.support_factorization y).symm
  rw [hsupp]
  exact Nat.prod_factorization_pow_eq_self hy

lemma smoothPart_dvd (M : ℕ) {y : ℕ} (hy : y ≠ 0) : smoothPart M y ∣ y :=
  ⟨roughPart M y, (smoothPart_mul_roughPart hy).symm⟩

lemma roughPart_dvd (M : ℕ) {y : ℕ} (hy : y ≠ 0) : roughPart M y ∣ y :=
  ⟨smoothPart M y, by rw [mul_comm, smoothPart_mul_roughPart hy]⟩

lemma smoothPart_le (M : ℕ) {y : ℕ} (hy : y ≠ 0) : smoothPart M y ≤ y :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hy) (smoothPart_dvd M hy)

lemma roughPart_le (M : ℕ) {y : ℕ} (hy : y ≠ 0) : roughPart M y ≤ y :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hy) (roughPart_dvd M hy)

lemma isSmooth_smoothPart (M y : ℕ) : IsSmooth M (smoothPart M y) := by
  intro q hq hdvd
  unfold smoothPart at hdvd
  obtain ⟨p, hp, hqp⟩ := (hq.prime.dvd_finsetProd_iff _).mp hdvd
  have hp' := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hle := (Finset.mem_filter.mp hp).2
  have hqp' : q ∣ p := hq.prime.dvd_of_dvd_pow hqp
  have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp').mp hqp'
  exact heq ▸ hle

lemma isRough_roughPart (M y : ℕ) : IsRough M (roughPart M y) := by
  intro q hq hdvd
  unfold roughPart at hdvd
  obtain ⟨p, hp, hqp⟩ := (hq.prime.dvd_finsetProd_iff _).mp hdvd
  have hp' := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hlt := (Finset.mem_filter.mp hp).2
  have hqp' : q ∣ p := hq.prime.dvd_of_dvd_pow hqp
  have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp').mp hqp'
  exact heq ▸ hlt

lemma IsRough.of_le {M₁ M₂ y : ℕ} (h : M₁ ≤ M₂) (hr : IsRough M₂ y) : IsRough M₁ y :=
  fun p hp hdvd => lt_of_le_of_lt h (hr p hp hdvd)

lemma IsSmooth.mul {M a b : ℕ} (ha : IsSmooth M a) (hb : IsSmooth M b) : IsSmooth M (a * b) := by
  intro p hp hdvd
  rcases hp.dvd_mul.mp hdvd with h1 | h2
  · exact ha p hp h1
  · exact hb p hp h2

lemma isSmooth_of_lt {M s : ℕ} (hs0 : 0 < s) (hs : s < M) : IsSmooth M s := by
  intro p _ hdvd
  exact le_trans (Nat.le_of_dvd hs0 hdvd) hs.le

lemma coprime_of_isSmooth_isRough {M s r : ℕ} (hs : IsSmooth M s) (hr : IsRough M r) :
    Nat.Coprime s r := by
  refine Nat.coprime_of_dvd' fun p hp hps hpr => ?_
  have h1 := hs p hp hps
  have h2 := hr p hp hpr
  omega

lemma smoothPart_roughPart_unique {M y s r : ℕ} (hy : y ≠ 0)
    (hs : IsSmooth M s) (hr : IsRough M r) (hmul : s * r = y) :
    s = smoothPart M y ∧ r = roughPart M y := by
  have heq : s * r = smoothPart M y * roughPart M y := hmul.trans (smoothPart_mul_roughPart hy).symm
  have hc1 : Nat.Coprime s (roughPart M y) := coprime_of_isSmooth_isRough hs (isRough_roughPart M y)
  have hc2 : Nat.Coprime (smoothPart M y) r := coprime_of_isSmooth_isRough (isSmooth_smoothPart M y) hr
  have hs_dvd : s ∣ smoothPart M y := hc1.dvd_of_dvd_mul_right ⟨r, heq.symm⟩
  have hs_dvd' : smoothPart M y ∣ s := hc2.dvd_of_dvd_mul_right ⟨roughPart M y, heq⟩
  have hs_eq : s = smoothPart M y := Nat.dvd_antisymm hs_dvd hs_dvd'
  rw [hs_eq] at heq
  have hr_eq : r = roughPart M y := Nat.mul_left_cancel (smoothPart_pos M y) heq
  exact ⟨hs_eq, hr_eq⟩

lemma roughPart_mul_of_smooth {M s a : ℕ} (hs0 : s ≠ 0) (hs : IsSmooth M s) (ha : a ≠ 0) :
    roughPart M (s * a) = roughPart M a := by
  have hmul : (s * smoothPart M a) * roughPart M a = s * a := by
    rw [mul_assoc, smoothPart_mul_roughPart ha]
  have h := (smoothPart_roughPart_unique (mul_ne_zero hs0 ha)
    (hs.mul (isSmooth_smoothPart M a)) (isRough_roughPart M a) hmul).2
  exact h.symm

lemma roughPart_eq_self_of_rough {M y : ℕ} (hy : y ≠ 0) (hr : IsRough M y) :
    roughPart M y = y := by
  have h := (smoothPart_roughPart_unique hy (fun p hp hdp =>
    (hp.not_dvd_one hdp).elim) hr (one_mul y)).2
  exact h.symm

lemma roughPart_dvd_of_le {M₁ M₂ y : ℕ} (h : M₁ ≤ M₂) (hy : y ≠ 0) :
    roughPart M₂ y ∣ roughPart M₁ y := by
  have hr1 : IsRough M₁ (roughPart M₂ y) := (isRough_roughPart M₂ y).of_le h
  have hc : Nat.Coprime (roughPart M₂ y) (smoothPart M₁ y) :=
    (coprime_of_isSmooth_isRough (isSmooth_smoothPart M₁ y) hr1).symm
  have hdvd : roughPart M₂ y ∣ smoothPart M₁ y * roughPart M₁ y := by
    rw [smoothPart_mul_roughPart hy]
    exact roughPart_dvd M₂ hy
  exact hc.dvd_of_dvd_mul_left hdvd

lemma roughPart_le_of_le {M₁ M₂ y : ℕ} (h : M₁ ≤ M₂) (hy : y ≠ 0) :
    roughPart M₂ y ≤ roughPart M₁ y :=
  Nat.le_of_dvd (roughPart_pos M₁ y) (roughPart_dvd_of_le h hy)

def primesUpTo (M : ℕ) : Finset ℕ :=
  (Finset.Icc 1 M).filter Nat.Prime

def primorial (M : ℕ) : ℕ :=
  ∏ p ∈ primesUpTo M, p

lemma primorial_pos (M : ℕ) : 0 < primorial M := by
  unfold primorial
  exact Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos

lemma isRough_iff_coprime_primorial {M y : ℕ} (_hy : y ≠ 0) :
    IsRough M y ↔ Nat.Coprime y (primorial M) := by
  constructor
  · intro hr
    unfold primorial
    refine Nat.Coprime.prod_right fun p hp => ?_
    have hp_prime := (Finset.mem_filter.mp hp).2
    have hp_le := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    refine (hp_prime.coprime_iff_not_dvd.mpr ?_).symm
    intro hdvd
    have := hr p hp_prime hdvd
    omega
  · intro hcop p hp hdvd
    by_contra hle
    rw [not_lt] at hle
    have hp_mem : p ∈ primesUpTo M := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_lt.le, hle⟩, hp⟩
    have hpdvd : p ∣ primorial M := Finset.dvd_prod_of_mem _ hp_mem
    have h1 : p ∣ Nat.gcd y (primorial M) := Nat.dvd_gcd hdvd hpdvd
    rw [hcop.gcd_eq_one] at h1
    exact hp.not_dvd_one h1

lemma card_Icc_coprime_le {N Q : ℕ} (hQ : 0 < Q) :
    (((Finset.Icc 1 N).filter (fun y => Nat.Coprime y Q)).card : ℝ) ≤
      (N : ℝ) * (Q.totient : ℝ) / (Q : ℝ) + (Q : ℝ) := by
  let F := (Finset.Icc 1 N).filter (fun y => Nat.Coprime y Q)
  let R := (Finset.range Q).filter (fun r => Nat.Coprime r Q)
  have hR_card : R.card = Q.totient := by
    rw [Nat.totient_eq_card_coprime]
    congr 1
    ext r
    simp only [R, Finset.mem_filter, Finset.mem_range]
    rw [Nat.coprime_comm]
  have hsub : F ⊆ (Finset.range (N / Q + 1)).biUnion (fun k => R.image (fun r => k * Q + r)) := by
    intro y hy
    have hyN := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).2
    have hycop := (Finset.mem_filter.mp hy).2
    refine Finset.mem_biUnion.mpr ⟨y / Q, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hyN)), ?_⟩
    refine Finset.mem_image.mpr ⟨y % Q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt y hQ), ?_⟩, ?_⟩
    · have hdecomp : y = y % Q + Q * (y / Q) := by
        linarith [Nat.div_add_mod' y Q]
      rw [hdecomp] at hycop
      exact (Nat.coprime_add_mul_left_left (y % Q) Q (y / Q)).mp hycop
    · rw [Nat.div_add_mod' y Q]
  have hcard_le : F.card ≤ (N / Q + 1) * Q.totient := by
    calc F.card
        ≤ ((Finset.range (N / Q + 1)).biUnion (fun k => R.image (fun r => k * Q + r))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ _ ∈ Finset.range (N / Q + 1), (R.image (fun r => _ * Q + r)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ Finset.range (N / Q + 1), R.card :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = (N / Q + 1) * Q.totient := by simp [hR_card]
  have hreal : (F.card : ℝ) ≤ ((N / Q : ℕ) : ℝ) * (Q.totient : ℝ) + (Q.totient : ℝ) := by
    have : (F.card : ℝ) ≤ (((N / Q + 1) * Q.totient : ℕ) : ℝ) := by exact_mod_cast hcard_le
    push_cast at this
    linarith
  have hdiv : ((N / Q : ℕ) : ℝ) ≤ (N : ℝ) / (Q : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hQ)]
    exact_mod_cast Nat.div_mul_le_self N Q
  have htot : (Q.totient : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.totient_le Q
  have hmul : ((N / Q : ℕ) : ℝ) * (Q.totient : ℝ) ≤ (N : ℝ) * (Q.totient : ℝ) / (Q : ℝ) := by
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg _)
  linarith

lemma totient_div_eq_prod_of_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (((∏ p ∈ S, p).totient : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ)) = ∏ p ∈ S, (1 - 1 / (p : ℝ)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp_not ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ S, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hq' := hS' q hq
      exact (Nat.coprime_primes hp hq').mpr (fun heq => hp_not (heq ▸ hq))
    rw [Finset.prod_insert hp_not, Finset.prod_insert hp_not, Nat.totient_mul hcop, Nat.totient_prime hp]
    rw [Nat.cast_mul, Nat.cast_mul]
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]
    rw [hp1, mul_div_mul_comm, ih hS']
    congr 1
    field_simp [hp_pos.ne']

lemma harmonic_two_pow_ge (k : ℕ) :
    1 + (k : ℝ) / 2 ≤ ∑ i ∈ Finset.range (2 ^ k), (1 / (i + 1 : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.range (2 ^ (k + 1)) =
        Finset.range (2 ^ k) ∪ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range (2 ^ k)) (Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ)) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_range, Finset.mem_Ico] at hi1 hi2
      omega
    have htail : (1 / 2 : ℝ) ≤ ∑ i ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ), (1 / (i + 1 : ℝ)) := by
      have hterm : ∀ i ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ),
          (1 / (2 ^ (k + 1) : ℝ)) ≤ (1 / (i + 1 : ℝ)) := by
        intro i hi
        have hi_lt := (Finset.mem_Ico.mp hi).2
        have hpos : (0 : ℝ) < (i + 1 : ℝ) := by positivity
        rw [one_div_le_one_div (by positivity) hpos]
        exact_mod_cast hi_lt
      calc (1 / 2 : ℝ)
          = (2 ^ k : ℝ) * (1 / (2 ^ (k + 1) : ℝ)) := by
            rw [pow_succ]
            have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
            field_simp [h2k]
        _ = ∑ _ ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ), (1 / (2 ^ (k + 1) : ℝ)) := by
            have hcard : (Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ)).card = 2 ^ k := by
              rw [Nat.card_Ico, pow_succ]
              omega
            simp [hcard]
        _ ≤ ∑ i ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ), (1 / (i + 1 : ℝ)) :=
            Finset.sum_le_sum hterm
    rw [hsplit, Finset.sum_union hdisj]
    push_cast
    linarith

lemma sum_inv_supported_le (M K : ℕ) (hK : 1 ≤ K)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    open scoped Classical in
    ∑ k ∈ (Finset.Icc 1 M).filter (fun k => ∀ p, p.Prime → p ∣ k → p ∈ S ∧ k.factorization p < K),
      (1 / (k : ℝ)) ≤
    ∏ p ∈ S, (∑ e ∈ Finset.range K, (1 / (p : ℝ)) ^ e) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hsub : (Finset.Icc 1 M).filter
        (fun k => ∀ p, p.Prime → p ∣ k → p ∈ (∅ : Finset ℕ) ∧ k.factorization p < K) ⊆ {1} := by
      intro k hk
      have hk_prop := (Finset.mem_filter.mp hk).2
      rw [Finset.mem_singleton]
      by_contra hne1
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
      exact Finset.notMem_empty p (hk_prop p hp hpdvd).1
    calc ∑ k ∈ (Finset.Icc 1 M).filter _, (1 / (k : ℝ))
        ≤ ∑ k ∈ ({1} : Finset ℕ), (1 / (k : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = 1 := by simp
  | @insert p S hp_not ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    let F := (Finset.Icc 1 M).filter
      (fun k => ∀ q, q.Prime → q ∣ k → q ∈ insert p S ∧ k.factorization q < K)
    let FS := (Finset.Icc 1 M).filter
      (fun k => ∀ q, q.Prime → q ∣ k → q ∈ S ∧ k.factorization q < K)
    have hF_split : F = (Finset.range K).biUnion (fun e => F.filter (fun k => k.factorization p = e)) := by
      ext k
      rw [Finset.mem_biUnion]
      constructor
      · intro hk
        have hk_prop := (Finset.mem_filter.mp hk).2
        by_cases hpd : p ∣ k
        · have hlt := (hk_prop p hp hpd).2
          exact ⟨k.factorization p, Finset.mem_range.mpr hlt, Finset.mem_filter.mpr ⟨hk, rfl⟩⟩
        · have he0 : k.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpd
          exact ⟨0, Finset.mem_range.mpr hK, Finset.mem_filter.mpr ⟨hk, he0⟩⟩
      · rintro ⟨e, _, hke⟩
        exact (Finset.mem_filter.mp hke).1
    have hdisj : (Finset.range K : Set ℕ).PairwiseDisjoint
        (fun e => F.filter (fun k => k.factorization p = e)) := by
      intro e₁ _ e₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro k hk₁ hk₂
      have h1 := (Finset.mem_filter.mp hk₁).2
      have h2 := (Finset.mem_filter.mp hk₂).2
      exact hne (h1.symm.trans h2)
    have hterm_e : ∀ e ∈ Finset.range K,
        ∑ k ∈ F.filter (fun k => k.factorization p = e), (1 / (k : ℝ)) ≤
        (1 / (p : ℝ)) ^ e * ∑ k₀ ∈ FS, (1 / (k₀ : ℝ)) := by
      intro e he
      let Fe := F.filter (fun k => k.factorization p = e)
      have hinj : Set.InjOn (fun k => k / p ^ e) Fe := by
        intro k₁ hk₁ k₂ hk₂ heq
        have he₁ : k₁.factorization p = e := (Finset.mem_filter.mp hk₁).2
        have he₂ : k₂.factorization p = e := (Finset.mem_filter.mp hk₂).2
        have hd₁ : p ^ e ∣ k₁ := he₁ ▸ Nat.ordProj_dvd k₁ p
        have hd₂ : p ^ e ∣ k₂ := he₂ ▸ Nat.ordProj_dvd k₂ p
        dsimp at heq
        calc k₁ = (k₁ / p ^ e) * p ^ e := (Nat.div_mul_cancel hd₁).symm
          _ = (k₂ / p ^ e) * p ^ e := by rw [heq]
          _ = k₂ := Nat.div_mul_cancel hd₂
      have hsub_FS : Fe.image (fun k => k / p ^ e) ⊆ FS := by
        intro k₀ hk₀
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hk₀
        have hkF := (Finset.mem_filter.mp hk).1
        have heq_e : k.factorization p = e := (Finset.mem_filter.mp hk).2
        have hk1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hkF).1).1
        have hkM := (Finset.mem_Icc.mp (Finset.mem_filter.mp hkF).1).2
        have hk_prop := (Finset.mem_filter.mp hkF).2
        have hd : p ^ e ∣ k := heq_e ▸ Nat.ordProj_dvd k p
        have hk₀_pos : 0 < k / p ^ e := Nat.div_pos (Nat.le_of_dvd hk1 hd) (pow_pos hp.pos e)
        have hnot_p : ¬ p ∣ k / p ^ e := by
          intro hpdvd
          have hmul_dvd : p ^ (e + 1) ∣ k := by
            rw [pow_succ', ← Nat.div_mul_cancel hd]
            exact mul_dvd_mul_right hpdvd (p ^ e)
          have hle := (hp.pow_dvd_iff_le_factorization (by omega)).mp hmul_dvd
          omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk₀_pos, le_trans (Nat.div_le_self _ _) hkM⟩, ?_⟩
        intro q hq hqdvd
        have hqk : q ∣ k := dvd_trans hqdvd (Nat.div_dvd_of_dvd hd)
        have hq_mem := hk_prop q hq hqk
        have hqp : q ≠ p := fun heqp => hnot_p (heqp ▸ hqdvd)
        refine ⟨(Finset.mem_insert.mp hq_mem.1).resolve_left hqp, ?_⟩
        have hfac_dvd : (k / p ^ e).factorization q ≤ k.factorization q :=
          (Nat.factorization_le_iff_dvd (by omega) (by omega)).mpr (Nat.div_dvd_of_dvd hd) q
        exact lt_of_le_of_lt hfac_dvd hq_mem.2
      have hrewrite : ∑ k ∈ Fe, (1 / (k : ℝ)) =
          (1 / (p : ℝ)) ^ e * ∑ k ∈ Fe, (1 / ((k / p ^ e : ℕ) : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkF := (Finset.mem_filter.mp hk).1
        have hk1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hkF).1).1
        have heq_e : k.factorization p = e := (Finset.mem_filter.mp hk).2
        have hd : p ^ e ∣ k := heq_e ▸ Nat.ordProj_dvd k p
        have hmul_eq : ((k / p ^ e : ℕ) : ℝ) * (p : ℝ) ^ e = (k : ℝ) := by
          exact_mod_cast Nat.div_mul_cancel hd
        have hp_pos : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (Nat.cast_pos.mpr hp.pos) e
        have hk0_pos_r : (0 : ℝ) < ((k / p ^ e : ℕ) : ℝ) := by
          exact_mod_cast Nat.div_pos (Nat.le_of_dvd hk1 hd) (pow_pos hp.pos e)
        calc 1 / (k : ℝ)
            = 1 / (((k / p ^ e : ℕ) : ℝ) * (p : ℝ) ^ e) := by rw [hmul_eq]
          _ = (1 / (p : ℝ)) ^ e * (1 / ((k / p ^ e : ℕ) : ℝ)) := by
              rw [one_div_pow]
              field_simp [hp_pos.ne', hk0_pos_r.ne']
      calc ∑ k ∈ Fe, (1 / (k : ℝ))
          = (1 / (p : ℝ)) ^ e * ∑ k ∈ Fe, (1 / ((k / p ^ e : ℕ) : ℝ)) := hrewrite
        _ = (1 / (p : ℝ)) ^ e * ∑ k₀ ∈ Fe.image (fun k => k / p ^ e), (1 / (k₀ : ℝ)) := by
            congr 1
            exact (Finset.sum_image (f := fun k₀ : ℕ => (1 / (k₀ : ℝ))) hinj).symm
        _ ≤ (1 / (p : ℝ)) ^ e * ∑ k₀ ∈ FS, (1 / (k₀ : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub_FS fun _ _ _ => by positivity
    rw [Finset.prod_insert hp_not]
    calc ∑ k ∈ F, (1 / (k : ℝ))
        = ∑ e ∈ Finset.range K, ∑ k ∈ F.filter (fun k => k.factorization p = e), (1 / (k : ℝ)) := by
          conv_lhs => rw [hF_split]
          exact Finset.sum_biUnion hdisj
      _ ≤ ∑ e ∈ Finset.range K, ((1 / (p : ℝ)) ^ e * ∑ k₀ ∈ FS, (1 / (k₀ : ℝ))) :=
          Finset.sum_le_sum hterm_e
      _ = (∑ e ∈ Finset.range K, (1 / (p : ℝ)) ^ e) * ∑ k₀ ∈ FS, (1 / (k₀ : ℝ)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ e ∈ Finset.range K, (1 / (p : ℝ)) ^ e) *
            ∏ q ∈ S, (∑ e ∈ Finset.range K, (1 / (q : ℝ)) ^ e) := by
          refine mul_le_mul_of_nonneg_left (ih hS') ?_
          exact Finset.sum_nonneg fun _ _ => by positivity

lemma exists_prod_one_sub_inv_prime_lt :
    ∀ δ > (0 : ℝ), ∃ M : ℕ, 100 ≤ M ∧ (∏ p ∈ primesUpTo M, (1 - 1 / (p : ℝ))) < δ := by
  classical
  intro δ hδ
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / δ)
  let M := max 100 (2 ^ k)
  have hM100 : 100 ≤ M := le_max_left _ _
  have hM1 : 1 ≤ M := by omega
  have h_harm : 1 / δ < ∑ i ∈ Finset.Icc 1 M, (1 / (i : ℝ)) := by
    have h2k : (2 ^ k : ℕ) ≤ M := le_max_right _ _
    have hsum1 : ∑ i ∈ Finset.range (2 ^ k), (1 / (i + 1 : ℝ)) =
        ∑ i ∈ Finset.Icc (1 : ℕ) (2 ^ k), (1 / (i : ℝ)) := by
      rw [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one,
        ← Finset.sum_Ico_add' (fun i : ℕ => (1 / (i : ℝ))) 0 (2 ^ k) 1, Finset.range_eq_Ico]
      simp
    have hsum2 : ∑ i ∈ Finset.Icc (1 : ℕ) (2 ^ k), (1 / (i : ℝ)) ≤
        ∑ i ∈ Finset.Icc (1 : ℕ) M, (1 / (i : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right h2k)
        (fun (_ : ℕ) _ _ => by positivity)
    have hge := harmonic_two_pow_ge k
    have h2d : 2 / δ = 2 * (1 / δ) := by ring
    rw [h2d] at hk
    linarith
  have h_all : Finset.Icc 1 M ⊆ (Finset.Icc 1 M).filter
      (fun i => ∀ p, p.Prime → p ∣ i → p ∈ primesUpTo M ∧ i.factorization p < M + 1) := by
    intro i hi
    refine Finset.mem_filter.mpr ⟨hi, ?_⟩
    intro p hp hpd
    have hi1 := (Finset.mem_Icc.mp hi).1
    have hiM := (Finset.mem_Icc.mp hi).2
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_lt.le,
      le_trans (Nat.le_of_dvd hi1 hpd) hiM⟩, hp⟩, ?_⟩
    have hpow_le : p ^ (i.factorization p) ≤ i :=
      Nat.le_of_dvd hi1 (Nat.ordProj_dvd i p)
    have h2_le : 2 ^ (i.factorization p) ≤ p ^ (i.factorization p) :=
      Nat.pow_le_pow_left hp.two_le _
    have hlt_pow : i.factorization p < 2 ^ (i.factorization p) := Nat.lt_two_pow_self
    omega
  have h_euler := sum_inv_supported_le M (M + 1) (by omega) (primesUpTo M)
    (fun p hp => (Finset.mem_filter.mp hp).2)
  have h_geom : ∏ p ∈ primesUpTo M, (∑ e ∈ Finset.range (M + 1), (1 / (p : ℝ)) ^ e) ≤
      ∏ p ∈ primesUpTo M, (1 - 1 / (p : ℝ))⁻¹ := by
    refine Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) ?_
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    have hlt1 : (1 / (p : ℝ)) < 1 := by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp'.two_le
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp2]
    have hmul_eq : (∑ e ∈ Finset.range (M + 1), (1 / (p : ℝ)) ^ e) * (1 - 1 / (p : ℝ)) =
        1 - (1 / (p : ℝ)) ^ (M + 1) := geom_sum_mul_neg (1 / (p : ℝ)) (M + 1)
    have hle1 : (∑ e ∈ Finset.range (M + 1), (1 / (p : ℝ)) ^ e) * (1 - 1 / (p : ℝ)) ≤ 1 := by
      rw [hmul_eq]
      have : 0 ≤ (1 / (p : ℝ)) ^ (M + 1) := by positivity
      linarith
    rw [← one_div, le_div_iff₀ (sub_pos.mpr hlt1)]
    exact hle1
  have h_prod_pos : 0 < ∏ p ∈ primesUpTo M, (1 - 1 / (p : ℝ)) := by
    refine Finset.prod_pos fun p hp => ?_
    have hp' := (Finset.mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp'.two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have h_inv_gt : 1 / δ < (∏ p ∈ primesUpTo M, (1 - 1 / (p : ℝ)))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    calc 1 / δ < ∑ i ∈ Finset.Icc 1 M, (1 / (i : ℝ)) := h_harm
      _ ≤ ∑ i ∈ (Finset.Icc 1 M).filter _, (1 / (i : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg h_all fun _ _ _ => by positivity
      _ ≤ ∏ p ∈ primesUpTo M, (∑ e ∈ Finset.range (M + 1), (1 / (p : ℝ)) ^ e) := h_euler
      _ ≤ ∏ p ∈ primesUpTo M, (1 - 1 / (p : ℝ))⁻¹ := h_geom
  refine ⟨M, hM100, ?_⟩
  have hlt := (inv_lt_inv₀ (inv_pos.mpr h_prod_pos) (by positivity : 0 < 1 / δ)).mpr h_inv_gt
  simpa using hlt

lemma sum_log_div_prime_le {M : ℕ} (hM : 1 ≤ M) :
    ∑ p ∈ primesUpTo M, Real.log (p : ℝ) / (p : ℝ) ≤ 2 * Real.log (M : ℝ) := by
  by_cases hM1 : M = 1
  · subst hM1
    have hemp : primesUpTo 1 = ∅ := by
      ext p
      simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and]
      intro _ hp
      have := hp.two_le
      omega
    simp [hemp]
  have hfac_eq : ∀ k : ℕ, 1 ≤ k → k.factorial = ∏ x ∈ Finset.Icc 1 k, x := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro _
      rw [Nat.factorial_succ, Finset.prod_Icc_succ_top (by omega)]
      by_cases hk : k = 0
      · subst hk; simp
      · rw [ih (by omega), mul_comm]
  have hp_dvd : ∀ p ∈ primesUpTo M, p ^ (M / p) ∣ M.factorial := by
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    let Ap := (Finset.Icc 1 (M / p)).image (· * p)
    have hsub : Ap ⊆ Finset.Icc 1 M := by
      intro x hx
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
      have hm1 := (Finset.mem_Icc.mp hm).1
      have hmM := (Finset.mem_Icc.mp hm).2
      exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hm1 hp'.pos,
        le_trans (Nat.mul_le_mul_right p hmM) (Nat.div_mul_le_self M p)⟩
    have hprod_Ap : ∏ x ∈ Ap, x = (∏ m ∈ Finset.Icc 1 (M / p), m) * p ^ (M / p) := by
      rw [Finset.prod_image (fun a _ b _ hab => Nat.mul_right_cancel hp'.pos hab)]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
      simp
    have hdvd_Ap : p ^ (M / p) ∣ ∏ x ∈ Ap, x := by
      rw [hprod_Ap]
      exact dvd_mul_left _ _
    rw [hfac_eq M hM, ← Finset.prod_sdiff hsub]
    exact dvd_mul_of_dvd_right hdvd_Ap _
  have hprod_dvd : (∏ p ∈ primesUpTo M, p ^ (M / p)) ∣ M.factorial := by
    have hgen : ∀ S : Finset ℕ, S ⊆ primesUpTo M → (∏ p ∈ S, p ^ (M / p)) ∣ M.factorial := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | @insert p S hp_not ih =>
        intro hsub
        rw [Finset.prod_insert hp_not]
        have hp_mem := hsub (Finset.mem_insert_self p S)
        have hS_sub : S ⊆ primesUpTo M := fun q hq => hsub (Finset.mem_insert_of_mem hq)
        have hcop : Nat.Coprime (p ^ (M / p)) (∏ q ∈ S, q ^ (M / q)) := by
          refine Nat.Coprime.prod_right fun q hq => ?_
          have hp' := (Finset.mem_filter.mp hp_mem).2
          have hq' := (Finset.mem_filter.mp (hS_sub hq)).2
          exact ((Nat.coprime_primes hp' hq').mpr (fun heq => hp_not (heq ▸ hq))).pow _ _
        exact hcop.mul_dvd_of_dvd_of_dvd (hp_dvd p hp_mem) (ih hS_sub)
    exact hgen (primesUpTo M) Finset.Subset.rfl
  have hprod_le_fac : ∏ p ∈ primesUpTo M, p ^ (M / p) ≤ M.factorial :=
    Nat.le_of_dvd (Nat.factorial_pos M) hprod_dvd
  have hfac_le_pow : M.factorial ≤ M ^ M := by
    rw [hfac_eq M hM]
    calc ∏ x ∈ Finset.Icc 1 M, x
        ≤ ∏ _ ∈ Finset.Icc 1 M, M := Finset.prod_le_prod' fun x hx => (Finset.mem_Icc.mp hx).2
      _ = M ^ M := by simp
  have hprod_le : ∏ p ∈ primesUpTo M, p ^ (M / p) ≤ M ^ M := le_trans hprod_le_fac hfac_le_pow
  have hprod_pos : (0 : ℝ) < ((∏ p ∈ primesUpTo M, p ^ (M / p) : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun p hp => by
      have hp' := (Finset.mem_filter.mp hp).2
      exact pow_pos hp'.pos _
  have hlog : ∑ p ∈ primesUpTo M, ((M / p : ℕ) : ℝ) * Real.log (p : ℝ) ≤ (M : ℝ) * Real.log (M : ℝ) := by
    have hreal : ((∏ p ∈ primesUpTo M, p ^ (M / p) : ℕ) : ℝ) ≤ ((M ^ M : ℕ) : ℝ) := by
      exact_mod_cast hprod_le
    have hle := Real.log_le_log hprod_pos hreal
    push_cast at hle
    rw [Real.log_prod (fun p hp => by
      have hp' := (Finset.mem_filter.mp hp).2
      exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hp'.ne_zero)), Real.log_pow] at hle
    simpa [Real.log_pow] using hle
  have hterm : ∀ p ∈ primesUpTo M,
      (M : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) ≤ 2 * ((M / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    have hpM := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp'.pos
    have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hp'.one_lt.le)
    have hdiv_ge1 : 1 ≤ M / p := Nat.div_pos hpM hp'.pos
    have hlt : (M : ℝ) / (p : ℝ) < ((M / p : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hp_pos]
      have hnat : M < M / p * p + p := Nat.lt_div_mul_add hp'.pos
      have hreal : (M : ℝ) < ((M / p : ℕ) : ℝ) * (p : ℝ) + (p : ℝ) := by exact_mod_cast hnat
      linarith
    have hle2 : (M : ℝ) / (p : ℝ) ≤ 2 * ((M / p : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ ((M / p : ℕ) : ℝ) := by exact_mod_cast hdiv_ge1
      linarith
    calc (M : ℝ) * (Real.log (p : ℝ) / (p : ℝ))
        = ((M : ℝ) / (p : ℝ)) * Real.log (p : ℝ) := by ring
      _ ≤ (2 * ((M / p : ℕ) : ℝ)) * Real.log (p : ℝ) := mul_le_mul_of_nonneg_right hle2 hlog_nn
      _ = 2 * ((M / p : ℕ) : ℝ) * Real.log (p : ℝ) := by ring
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hsum_mul : (M : ℝ) * ∑ p ∈ primesUpTo M, Real.log (p : ℝ) / (p : ℝ) ≤
      (M : ℝ) * (2 * Real.log (M : ℝ)) := by
    rw [Finset.mul_sum]
    calc ∑ p ∈ primesUpTo M, (M : ℝ) * (Real.log (p : ℝ) / (p : ℝ))
        ≤ ∑ p ∈ primesUpTo M, 2 * ((M / p : ℕ) : ℝ) * Real.log (p : ℝ) := Finset.sum_le_sum hterm
      _ = 2 * ∑ p ∈ primesUpTo M, ((M / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 2 * ((M : ℝ) * Real.log (M : ℝ)) := mul_le_mul_of_nonneg_left hlog (by norm_num)
      _ = (M : ℝ) * (2 * Real.log (M : ℝ)) := by ring
  exact le_of_mul_le_mul_left hsum_mul hMpos

lemma sum_inv_prime_Ioc_sq_le {B : ℕ} (hB : 2 ≤ B) :
    ∑ p ∈ (Finset.Ioc B (B ^ 2)).filter Nat.Prime, (1 / (p : ℝ)) ≤ 4 := by
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hlogB : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
  have hsub : (Finset.Ioc B (B ^ 2)).filter Nat.Prime ⊆ primesUpTo (B ^ 2) := by
    intro p hp
    have hmem := (Finset.mem_filter.mp hp).1
    have hp' := (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp'.one_lt.le, (Finset.mem_Ioc.mp hmem).2⟩, hp'⟩
  have hterm : ∀ p ∈ (Finset.Ioc B (B ^ 2)).filter Nat.Prime,
      Real.log (B : ℝ) * (1 / (p : ℝ)) ≤ Real.log (p : ℝ) / (p : ℝ) := by
    intro p hp
    have hBp := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    have hlog_le : Real.log (B : ℝ) ≤ Real.log (p : ℝ) :=
      Real.log_le_log hBpos (by exact_mod_cast hBp.le)
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right hlog_le (Nat.cast_nonneg _)
  have hsum : Real.log (B : ℝ) * ∑ p ∈ (Finset.Ioc B (B ^ 2)).filter Nat.Prime, (1 / (p : ℝ)) ≤
      Real.log (B : ℝ) * 4 := by
    rw [Finset.mul_sum]
    calc ∑ p ∈ (Finset.Ioc B (B ^ 2)).filter Nat.Prime, Real.log (B : ℝ) * (1 / (p : ℝ))
        ≤ ∑ p ∈ (Finset.Ioc B (B ^ 2)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ p ∈ primesUpTo (B ^ 2), Real.log (p : ℝ) / (p : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_
          have hp1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
          exact div_nonneg (Real.log_nonneg (by exact_mod_cast hp1)) (Nat.cast_nonneg _)
      _ ≤ 2 * Real.log ((B ^ 2 : ℕ) : ℝ) := sum_log_div_prime_le (by nlinarith)
      _ = Real.log (B : ℝ) * 4 := by
          push_cast
          rw [Real.log_pow]
          ring
  exact le_of_mul_le_mul_left hsum hlogB

lemma sum_inv_prime_Ioc_pow_two_pow_le {A : ℕ} (hA : 2 ≤ A) (s : ℕ) :
    ∑ p ∈ (Finset.Ioc A (A ^ (2 ^ s))).filter Nat.Prime, (1 / (p : ℝ)) ≤ 4 * (s : ℝ) := by
  induction s with
  | zero =>
    have hemp : (Finset.Ioc A (A ^ (2 ^ 0))).filter Nat.Prime = ∅ := by
      ext p
      simp
    rw [hemp]
    simp
  | succ s ih =>
    let B := A ^ (2 ^ s)
    have hB2 : 2 ≤ B := by
      have : 2 ^ 1 ≤ A ^ (2 ^ s) := by
        calc 2 ^ 1 ≤ 2 ^ (2 ^ s) := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
          _ ≤ A ^ (2 ^ s) := Nat.pow_le_pow_left hA _
      omega
    have hAB : A ≤ B := le_self_pow₀ (by omega) (by positivity)
    have hpow_eq : A ^ (2 ^ (s + 1)) = B ^ 2 := by
      dsimp [B]
      rw [← pow_mul, pow_succ]
    have hsplit : (Finset.Ioc A (A ^ (2 ^ (s + 1)))).filter Nat.Prime =
        ((Finset.Ioc A B).filter Nat.Prime) ∪ ((Finset.Ioc B (B ^ 2)).filter Nat.Prime) := by
      ext p
      rw [hpow_eq]
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_union]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        by_cases hle : p ≤ B
        · left; exact ⟨⟨h1, hle⟩, hp⟩
        · right; exact ⟨⟨not_le.mp hle, h2⟩, hp⟩
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨h1, le_trans h2 (le_self_pow₀ (by omega) (by norm_num))⟩, hp⟩
        · exact ⟨⟨lt_of_le_of_lt hAB h1, h2⟩, hp⟩
    have hdisj : Disjoint ((Finset.Ioc A B).filter Nat.Prime) ((Finset.Ioc B (B ^ 2)).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have hle := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp1).1).2
      have hgt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hsq := sum_inv_prime_Ioc_sq_le hB2
    push_cast
    linarith

lemma one_sub_ge_exp_neg_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  have h2 : 1 ≤ (1 - x) * (1 + 2 * x) := by nlinarith
  have h3 : 1 ≤ (1 - x) * Real.exp (2 * x) :=
    le_trans h2 (mul_le_mul_of_nonneg_left h1 (by linarith))
  have hexp : 0 < Real.exp (2 * x) := Real.exp_pos _
  rw [show (-2 * x) = -(2 * x) by ring, Real.exp_neg, inv_le_iff_one_le_mul₀ hexp]
  simpa [mul_comm] using h3

lemma prod_one_sub_inv_prime_Ioc_ge {A : ℕ} (hA : 2 ≤ A) (s : ℕ) :
    Real.exp (-8 * (s : ℝ)) ≤
      ∏ p ∈ (Finset.Ioc A (A ^ (2 ^ s))).filter Nat.Prime, (1 - 1 / (p : ℝ)) := by
  let S := (Finset.Ioc A (A ^ (2 ^ s))).filter Nat.Prime
  have hterm : ∀ p ∈ S, Real.exp (-2 * (1 / (p : ℝ))) ≤ 1 - 1 / (p : ℝ) := by
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp'.two_le
    exact one_sub_ge_exp_neg_two_mul (by positivity) (one_div_le_one_div_of_le (by norm_num) hp2)
  have hprod_ge : ∏ p ∈ S, Real.exp (-2 * (1 / (p : ℝ))) ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ)) :=
    Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) hterm
  rw [← Real.exp_sum] at hprod_ge
  have hsum_le : -8 * (s : ℝ) ≤ ∑ p ∈ S, (-2 * (1 / (p : ℝ))) := by
    rw [← Finset.mul_sum]
    have := sum_inv_prime_Ioc_pow_two_pow_le hA s
    linarith
  exact le_trans (Real.exp_le_exp.mpr hsum_le) hprod_ge

lemma pow_mul_three_fourths_pow_le (k : ℕ) (hk : 1 ≤ k) (c : ℕ) (hc1 : 1 ≤ c) (hck : c ≤ k) :
    ∀ e : ℕ, 1 ≤ e → (e : ℝ) ^ c * (3 / 4 : ℝ) ^ e ≤ (4 * k : ℝ) ^ k := by
  have hexp_fourth : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
    have h4 : (Real.exp (1 / 4 : ℝ)) ^ 4 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have hpow4 : Real.exp 1 ≤ (4 / 3 : ℝ) ^ 4 := by
      have := Real.exp_one_lt_d9
      norm_num at *
      linarith
    have hpow_le : (Real.exp (1 / 4 : ℝ)) ^ 4 ≤ (4 / 3 : ℝ) ^ 4 := h4 ▸ hpow4
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hpow_le
  have hstep : ∀ e : ℕ, 4 * c ≤ e →
      ((e + 1 : ℕ) : ℝ) ^ c * (3 / 4 : ℝ) ^ (e + 1) ≤ (e : ℝ) ^ c * (3 / 4 : ℝ) ^ e := by
    intro e he
    have he_pos : (0 : ℝ) < (e : ℝ) := by
      have : 0 < e := by omega
      exact_mod_cast this
    have hratio : ((e + 1 : ℝ) / (e : ℝ)) ^ c ≤ 4 / 3 := by
      have h1 : (e + 1 : ℝ) / (e : ℝ) ≤ 1 + 1 / (4 * (c : ℝ)) := by
        rw [add_div, div_self he_pos.ne']
        refine add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) ?_)
        exact_mod_cast he
      have h2 : (1 + 1 / (4 * (c : ℝ))) ≤ Real.exp (1 / (4 * (c : ℝ))) := by
        linarith [Real.add_one_le_exp (1 / (4 * (c : ℝ)))]
      have h3 : ((e + 1 : ℝ) / (e : ℝ)) ^ c ≤ (Real.exp (1 / (4 * (c : ℝ)))) ^ c :=
        pow_le_pow_left₀ (by positivity) (le_trans h1 h2) c
      rw [← Real.exp_nat_mul] at h3
      have hmul_eq : (c : ℝ) * (1 / (4 * (c : ℝ))) = 1 / 4 := by
        have hc0 : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hc0]
      rw [hmul_eq] at h3
      exact le_trans h3 hexp_fourth
    have hpow_le : ((e + 1 : ℕ) : ℝ) ^ c ≤ (4 / 3 : ℝ) * (e : ℝ) ^ c := by
      push_cast
      rw [← div_le_iff₀ (pow_pos he_pos c), ← div_pow]
      exact hratio
    calc ((e + 1 : ℕ) : ℝ) ^ c * (3 / 4 : ℝ) ^ (e + 1)
        ≤ ((4 / 3 : ℝ) * (e : ℝ) ^ c) * ((3 / 4 : ℝ) * (3 / 4 : ℝ) ^ e) := by
          rw [pow_succ']
          exact mul_le_mul_of_nonneg_right hpow_le (by positivity)
      _ = (e : ℝ) ^ c * (3 / 4 : ℝ) ^ e := by ring
  have hge_4c : ∀ m : ℕ, ((4 * c + m : ℕ) : ℝ) ^ c * (3 / 4 : ℝ) ^ (4 * c + m) ≤
      (4 * k : ℝ) ^ k := by
    intro m
    induction m with
    | zero =>
      have h34 : (3 / 4 : ℝ) ^ (4 * c) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      have hck_real : (4 * c : ℝ) ^ c ≤ (4 * k : ℝ) ^ k := by
        have hbase : (4 * c : ℝ) ≤ (4 * k : ℝ) := by exact_mod_cast (by omega : 4 * c ≤ 4 * k)
        have h1 : (4 * c : ℝ) ^ c ≤ (4 * k : ℝ) ^ c := pow_le_pow_left₀ (by positivity) hbase c
        have h2 : (4 * k : ℝ) ^ c ≤ (4 * k : ℝ) ^ k :=
          pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ 4 * k)) hck
        exact le_trans h1 h2
      calc ((4 * c + 0 : ℕ) : ℝ) ^ c * (3 / 4 : ℝ) ^ (4 * c + 0)
          = ((4 * c : ℕ) : ℝ) ^ c * (3 / 4 : ℝ) ^ (4 * c) := by simp
        _ ≤ ((4 * c : ℕ) : ℝ) ^ c * 1 := mul_le_mul_of_nonneg_left h34 (by positivity)
        _ ≤ (4 * k : ℝ) ^ k := by push_cast; linarith
    | succ m ih =>
      have h_le := hstep (4 * c + m) (by omega)
      have heq : 4 * c + (m + 1) = 4 * c + m + 1 := by omega
      rw [heq]
      exact le_trans h_le ih
  intro e he
  by_cases hle : e ≤ 4 * c
  · have h34 : (3 / 4 : ℝ) ^ e ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    have hek : (e : ℝ) ^ c ≤ (4 * k : ℝ) ^ k := by
      have hbase : (e : ℝ) ≤ (4 * k : ℝ) := by exact_mod_cast (by omega : e ≤ 4 * k)
      have h1 : (e : ℝ) ^ c ≤ (4 * k : ℝ) ^ c := pow_le_pow_left₀ (by positivity) hbase c
      have h2 : (4 * k : ℝ) ^ c ≤ (4 * k : ℝ) ^ k :=
        pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ 4 * k)) hck
      exact le_trans h1 h2
    calc (e : ℝ) ^ c * (3 / 4 : ℝ) ^ e
        ≤ (e : ℝ) ^ c * 1 := mul_le_mul_of_nonneg_left h34 (by positivity)
      _ ≤ (4 * k : ℝ) ^ k := by linarith
  · have hm : e = 4 * c + (e - 4 * c) := by omega
    rw [hm]
    exact hge_4c (e - 4 * c)

lemma sum_pow_div_prime_pow_le (k : ℕ) (hk : 1 ≤ k) (c : ℕ) (hc1 : 1 ≤ c) (hck : c ≤ k)
    {q E : ℕ} (hq : 2 ≤ q) :
    ∑ e ∈ Finset.Icc 1 E, (e : ℝ) ^ c / (q : ℝ) ^ e ≤ 6 * (4 * k : ℝ) ^ k / (q : ℝ) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hterm : ∀ e ∈ Finset.Icc 1 E,
      (e : ℝ) ^ c / (q : ℝ) ^ e ≤ (2 * (4 * k : ℝ) ^ k / (q : ℝ)) * (2 / 3 : ℝ) ^ (e - 1) := by
    intro e he
    have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
    have hpow_e := pow_mul_three_fourths_pow_le k hk c hc1 hck e he1
    have hq_pow : (q : ℝ) * (2 : ℝ) ^ (e - 1) ≤ (q : ℝ) ^ e := by
      have h1 : (2 : ℝ) ^ (e - 1) ≤ (q : ℝ) ^ (e - 1) :=
        pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hq) _
      calc (q : ℝ) * (2 : ℝ) ^ (e - 1)
          ≤ (q : ℝ) * (q : ℝ) ^ (e - 1) := mul_le_mul_of_nonneg_left h1 hqpos.le
        _ = (q : ℝ) ^ (1 + (e - 1)) := by rw [pow_add, pow_one]
        _ = (q : ℝ) ^ e := by congr 1; omega
    have he_pow_le : (e : ℝ) ^ c ≤ (4 * k : ℝ) ^ k * (4 / 3 : ℝ) ^ e := by
      calc (e : ℝ) ^ c = ((e : ℝ) ^ c * (3 / 4 : ℝ) ^ e) * (4 / 3 : ℝ) ^ e := by
            rw [mul_assoc, ← mul_pow]; norm_num
        _ ≤ (4 * k : ℝ) ^ k * (4 / 3 : ℝ) ^ e := mul_le_mul_of_nonneg_right hpow_e (by positivity)
    calc (e : ℝ) ^ c / (q : ℝ) ^ e
        ≤ ((4 * k : ℝ) ^ k * (4 / 3 : ℝ) ^ e) / ((q : ℝ) * (2 : ℝ) ^ (e - 1)) := by
          exact div_le_div₀ (by positivity) he_pow_le (by positivity) hq_pow
      _ = ((4 / 3 : ℝ) * (4 * k : ℝ) ^ k / (q : ℝ)) * (2 / 3 : ℝ) ^ (e - 1) := by
          have h43 : (4 / 3 : ℝ) ^ e = (4 / 3 : ℝ) ^ (e - 1) * (4 / 3 : ℝ) := by
            rw [← pow_succ, Nat.sub_add_cancel he1]
          rw [h43]
          have hpow23 : (2 / 3 : ℝ) ^ (e - 1) = (4 / 3 : ℝ) ^ (e - 1) / (2 : ℝ) ^ (e - 1) := by
            rw [← div_pow]
            norm_num
          rw [hpow23]
          ring
      _ ≤ (2 * (4 * k : ℝ) ^ k / (q : ℝ)) * (2 / 3 : ℝ) ^ (e - 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          refine div_le_div_of_nonneg_right ?_ hqpos.le
          refine mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hsum_geom : ∑ e ∈ Finset.Icc 1 E, (2 / 3 : ℝ) ^ (e - 1) ≤ 3 := by
    have hshift : ∑ e ∈ Finset.Icc 1 E, (2 / 3 : ℝ) ^ (e - 1) =
        ∑ i ∈ Finset.range E, (2 / 3 : ℝ) ^ i := by
      rw [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one,
        ← Finset.sum_Ico_add' (fun i : ℕ => (2 / 3 : ℝ) ^ (i - 1)) 0 E 1, Finset.range_eq_Ico]
      simp
    rw [hshift, geom_sum_eq (by norm_num)]
    have hpow_nn : 0 ≤ (2 / 3 : ℝ) ^ E := by positivity
    have hrew : ((2 / 3 : ℝ) ^ E - 1) / (2 / 3 - 1) = 3 * (1 - (2 / 3 : ℝ) ^ E) := by ring
    rw [hrew]
    linarith
  calc ∑ e ∈ Finset.Icc 1 E, (e : ℝ) ^ c / (q : ℝ) ^ e
      ≤ ∑ e ∈ Finset.Icc 1 E, (2 * (4 * k : ℝ) ^ k / (q : ℝ)) * (2 / 3 : ℝ) ^ (e - 1) :=
        Finset.sum_le_sum hterm
    _ = (2 * (4 * k : ℝ) ^ k / (q : ℝ)) * ∑ e ∈ Finset.Icc 1 E, (2 / 3 : ℝ) ^ (e - 1) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * (4 * k : ℝ) ^ k / (q : ℝ)) * 3 := mul_le_mul_of_nonneg_left hsum_geom (by positivity)
    _ = 6 * (4 * k : ℝ) ^ k / (q : ℝ) := by ring

lemma sum_image_le_of_nonneg {α β : Type*} [DecidableEq β] (t : Finset α) (f : α → β)
    (g : β → ℝ) (hg : ∀ x ∈ t, 0 ≤ g (f x)) :
    ∑ y ∈ t.image f, g y ≤ ∑ x ∈ t, g (f x) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem f hx)
    (fun x => g (f x))]
  refine Finset.sum_le_sum fun y hy => ?_
  obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hy
  have hmem : x₀ ∈ t.filter (fun x => f x = f x₀) := Finset.mem_filter.mpr ⟨hx₀, rfl⟩
  exact Finset.single_le_sum (fun x hx => hg x (Finset.mem_filter.mp hx).1) hmem

lemma sum_pow_finset_prod_le {P : Finset ℕ} (a : ℕ → ℝ) (ha : ∀ p ∈ P, 0 ≤ a p) (m : ℕ) :
    ∑ S ∈ P.powerset.filter (·.card = m), ∏ p ∈ S, a p ≤ (∑ p ∈ P, a p) ^ m := by
  induction m with
  | zero =>
    have hfilt : P.powerset.filter (·.card = 0) = {∅} := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton, Finset.card_eq_zero]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ Finset.empty_subset P, h⟩⟩
    rw [hfilt, Finset.sum_singleton, Finset.prod_empty, pow_zero]
  | succ m ih =>
    let Fm := P.powerset.filter (·.card = m)
    let Fm1 := P.powerset.filter (·.card = m + 1)
    let Pairs := (Fm ×ˢ P).filter (fun x => x.2 ∉ x.1)
    have hsub : Fm1 ⊆ Pairs.image (fun x => insert x.2 x.1) := by
      intro S hS
      have hSP := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
      have hcard := (Finset.mem_filter.mp hS).2
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨p, hpS⟩ := hne
      refine Finset.mem_image.mpr ⟨(S.erase p, p), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨?_, hSP hpS⟩, Finset.notMem_erase p S⟩, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (Finset.Subset.trans (Finset.erase_subset _ _) hSP), ?_⟩
        rw [Finset.card_erase_of_mem hpS, hcard]
        simp
      · exact Finset.insert_erase hpS
    have hsum_nonneg : ∀ x ∈ Pairs, 0 ≤ ∏ p ∈ insert x.2 x.1, a p := by
      intro x hx
      rcases Finset.mem_product.mp (Finset.mem_filter.mp hx).1 with ⟨hx1, hx2⟩
      have hx1P := Finset.mem_powerset.mp (Finset.mem_filter.mp hx1).1
      exact Finset.prod_nonneg fun p hp => by
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact ha _ hx2
        · exact ha _ (hx1P hp')
    have hprod_pairs : ∀ x ∈ Pairs, ∏ p ∈ insert x.2 x.1, a p = (∏ p ∈ x.1, a p) * a x.2 := by
      intro x hx
      have hnot := (Finset.mem_filter.mp hx).2
      rw [Finset.prod_insert hnot, mul_comm]
    have hPairs_le : ∑ x ∈ Pairs, (∏ p ∈ x.1, a p) * a x.2 ≤
        ∑ x ∈ Fm ×ˢ P, (∏ p ∈ x.1, a p) * a x.2 := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
      intro x hx _
      rcases Finset.mem_product.mp hx with ⟨hx1, hx2⟩
      have hx1P := Finset.mem_powerset.mp (Finset.mem_filter.mp hx1).1
      exact mul_nonneg (Finset.prod_nonneg fun p hp => ha p (hx1P hp)) (ha _ hx2)
    calc ∑ S ∈ Fm1, ∏ p ∈ S, a p
        ≤ ∑ S ∈ Pairs.image (fun x => insert x.2 x.1), ∏ p ∈ S, a p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ h _ => by
            rcases Finset.mem_image.mp h with ⟨x, hx, rfl⟩
            exact hsum_nonneg x hx
      _ ≤ ∑ x ∈ Pairs, ∏ p ∈ insert x.2 x.1, a p :=
          sum_image_le_of_nonneg Pairs (fun x => insert x.2 x.1) (fun S => ∏ p ∈ S, a p) hsum_nonneg
      _ = ∑ x ∈ Pairs, (∏ p ∈ x.1, a p) * a x.2 := Finset.sum_congr rfl hprod_pairs
      _ ≤ ∑ x ∈ Fm ×ˢ P, (∏ p ∈ x.1, a p) * a x.2 := hPairs_le
      _ = (∑ S ∈ Fm, ∏ p ∈ S, a p) * (∑ p ∈ P, a p) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun S _ => ?_
          dsimp only
          rw [← Finset.mul_sum]
      _ ≤ (∑ p ∈ P, a p) ^ m * (∑ p ∈ P, a p) :=
          mul_le_mul_of_nonneg_right ih (Finset.sum_nonneg ha)
      _ = (∑ p ∈ P, a p) ^ (m + 1) := (pow_succ _ _).symm

noncomputable def momentConst (k : ℕ) : ℝ :=
  ((k + 1 : ℕ) : ℝ) * (k : ℝ) ^ k * (6 * (4 * k : ℝ) ^ k) ^ k * (2 : ℝ) ^ k

lemma momentConst_pos {k : ℕ} (hk : 1 ≤ k) : 0 < momentConst k := by
  unfold momentConst
  positivity

lemma sum_Icc_log_smoothPart_pow_le (M n k : ℕ) (hM : 2 ≤ M) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ∑ y ∈ Finset.Icc 1 n, (Real.log (smoothPart M y : ℝ)) ^ k ≤
      (n : ℝ) * momentConst k * (Real.log (M : ℝ)) ^ k := by
  classical
  let P := primesUpTo M
  let E := Nat.log 2 n + 1
  have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
  have hP_prime : ∀ p ∈ P, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hlog_eq : ∀ y ∈ Finset.Icc 1 n,
      Real.log (smoothPart M y : ℝ) = ∑ p ∈ P, (y.factorization p : ℝ) * Real.log (p : ℝ) := by
    intro y hy
    have hy1 := (Finset.mem_Icc.mp hy).1
    have hsub : y.primeFactors.filter (· ≤ M) ⊆ P := by
      intro p hp
      have hpf := (Finset.mem_filter.mp hp).1
      have hp_prime := Nat.prime_of_mem_primeFactors hpf
      have hpM := (Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.one_lt.le, hpM⟩, hp_prime⟩
    have hsm_eq : smoothPart M y = ∏ p ∈ P, p ^ (y.factorization p) := by
      unfold smoothPart
      refine Finset.prod_subset hsub fun p hpP hpnot => ?_
      have hpM : p ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpP).1).2
      have hnot_pf : p ∉ y.primeFactors := fun hpf => hpnot (Finset.mem_filter.mpr ⟨hpf, hpM⟩)
      have hfac0 : y.factorization p = 0 := by
        by_contra hne0
        exact hnot_pf (Nat.mem_primeFactors.mpr ⟨hP_prime p hpP,
          (hP_prime p hpP).dvd_iff_one_le_factorization (by omega) |>.mpr (Nat.pos_of_ne_zero hne0), by omega⟩)
      simp [hfac0]
    rw [hsm_eq]
    push_cast
    rw [Real.log_prod fun p hp => pow_ne_zero _ (Nat.cast_ne_zero.mpr (hP_prime p hp).ne_zero)]
    refine Finset.sum_congr rfl fun p _ => by rw [Real.log_pow]
  have hpow_expand : ∀ y ∈ Finset.Icc 1 n,
      (Real.log (smoothPart M y : ℝ)) ^ k =
      ∑ f : Fin k → ↥P, ∏ i : Fin k, ((y.factorization (f i).1 : ℝ) * Real.log ((f i).1 : ℝ)) := by
    intro y hy
    rw [hlog_eq y hy, ← Finset.sum_attach P (fun p => (y.factorization p : ℝ) * Real.log (p : ℝ))]
    exact Fintype.sum_pow (fun p : ↥P => (y.factorization p.1 : ℝ) * Real.log (p.1 : ℝ)) k
  -- Bound for each f : Fin k → ↥P summed over y ∈ Icc 1 n
  let SOf : (Fin k → ↥P) → Finset ℕ := fun f => Finset.univ.image (fun i : Fin k => (f i).1)
  have hS_sub : ∀ f, SOf f ⊆ P := fun f q hq => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
    exact (f i).2
  let cOf : (Fin k → ↥P) → ℕ → ℕ := fun f q => (Finset.univ.filter (fun i : Fin k => (f i).1 = q)).card
  have hc_pos : ∀ f q, q ∈ SOf f → 1 ≤ cOf f q := fun f q hq => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hc_sum : ∀ f, ∑ q ∈ SOf f, cOf f q = k := fun f => by
    have h := Finset.card_eq_sum_card_fiberwise (f := fun i : Fin k => (f i).1)
      (s := (Finset.univ : Finset (Fin k))) (t := SOf f) (fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ _))
    simpa [cOf] using h.symm
  have hc_le : ∀ f q, cOf f q ≤ k := fun f q => by
    calc cOf f q ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
      _ = k := Fintype.card_fin k
  have hterm_f : ∀ f : Fin k → ↥P,
      ∑ y ∈ Finset.Icc 1 n, ∏ i : Fin k, ((y.factorization (f i).1 : ℝ) * Real.log ((f i).1 : ℝ)) ≤
      (n : ℝ) * (6 * (4 * k : ℝ) ^ k) ^ k * (Real.log (M : ℝ)) ^ (k - (SOf f).card) *
        ∏ q ∈ SOf f, (Real.log (q : ℝ) / (q : ℝ)) := by
    intro f
    let S := SOf f
    let c := cOf f
    have hprod_fib : ∀ y ∈ Finset.Icc 1 n,
        ∏ i : Fin k, ((y.factorization (f i).1 : ℝ) * Real.log ((f i).1 : ℝ)) =
        (∏ q ∈ S, (y.factorization q : ℝ) ^ (c q)) * ∏ q ∈ S, (Real.log (q : ℝ)) ^ (c q) := by
      intro y _
      rw [← Finset.prod_mul_distrib]
      have hfib := Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin k)))
        (t := S) (g := fun i : Fin k => (f i).1)
        (fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ i))
        (fun i => (y.factorization (f i).1 : ℝ) * Real.log ((f i).1 : ℝ))
      rw [← hfib]
      refine Finset.prod_congr rfl fun q _ => ?_
      have hconst : ∏ i ∈ Finset.univ.filter (fun i : Fin k => (f i).1 = q),
          ((y.factorization (f i).1 : ℝ) * Real.log ((f i).1 : ℝ)) =
          ∏ _ ∈ Finset.univ.filter (fun i : Fin k => (f i).1 = q),
            ((y.factorization q : ℝ) * Real.log (q : ℝ)) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        rw [(Finset.mem_filter.mp hi).2]
      rw [hconst, Finset.prod_const, mul_pow]
    have hfac_bound : ∀ y ∈ Finset.Icc 1 n, ∀ q ∈ S,
        (y.factorization q : ℝ) ^ (c q) ≤
        ∑ e ∈ Finset.Icc 1 E, (if q ^ e ∣ y then (e : ℝ) ^ (c q) else 0) := by
      intro y hy q hqS
      have hy1 := (Finset.mem_Icc.mp hy).1
      have hyn := (Finset.mem_Icc.mp hy).2
      have hqP := hS_sub f hqS
      have hq' := hP_prime q hqP
      by_cases h0 : y.factorization q = 0
      · rw [h0, Nat.cast_zero, zero_pow (Nat.ne_zero_of_lt (hc_pos f q hqS))]
        exact Finset.sum_nonneg fun e _ => by split_ifs <;> positivity
      · have hv_pos : 1 ≤ y.factorization q := Nat.pos_of_ne_zero h0
        have hv_lt : y.factorization q < E := by
          have hpow_le : 2 ^ (y.factorization q) ≤ n := by
            calc 2 ^ (y.factorization q) ≤ q ^ (y.factorization q) := Nat.pow_le_pow_left hq'.two_le _
              _ ≤ y := Nat.le_of_dvd hy1 (Nat.ordProj_dvd y q)
              _ ≤ n := hyn
          exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp
            (lt_of_le_of_lt hpow_le (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n))
        have hv_mem : y.factorization q ∈ Finset.Icc 1 E := Finset.mem_Icc.mpr ⟨hv_pos, hv_lt.le⟩
        have hsingle := Finset.single_le_sum (f := fun e : ℕ => if q ^ e ∣ y then (e : ℝ) ^ (c q) else 0)
          (fun (e : ℕ) _ => by split_ifs <;> positivity) hv_mem
        rw [if_pos (Nat.ordProj_dvd y q)] at hsingle
        exact hsingle
    have hprod_bound : ∀ y ∈ Finset.Icc 1 n,
        ∏ q ∈ S, (y.factorization q : ℝ) ^ (c q) ≤
        ∑ g ∈ S.attach.pi (fun _ => Finset.Icc 1 E),
          (if (∏ q ∈ S.attach, q.1 ^ (g q (Finset.mem_attach S q))) ∣ y then
            ∏ q ∈ S.attach, (g q (Finset.mem_attach S q) : ℝ) ^ (c q.1) else 0) := by
      intro y hy
      have h1 : ∏ q ∈ S.attach, (y.factorization q.1 : ℝ) ^ (c q.1) ≤
          ∏ q ∈ S.attach, ∑ e ∈ Finset.Icc 1 E, (if q.1 ^ e ∣ y then (e : ℝ) ^ (c q.1) else 0) :=
        Finset.prod_le_prod (fun _ _ => by positivity) (fun q _ => hfac_bound y hy q.1 q.2)
      rw [Finset.prod_attach S (fun q => (y.factorization q : ℝ) ^ (c q))] at h1
      rw [Finset.prod_sum] at h1
      refine le_trans h1 (le_of_eq (Finset.sum_congr rfl fun g _ => ?_))
      have hprod_attach :
          ∏ q ∈ S.attach.attach,
            (if q.1.1 ^ (g q.1 q.2) ∣ y then (g q.1 q.2 : ℝ) ^ (c q.1.1) else 0) =
          if (∏ q ∈ S.attach, q.1 ^ (g q (Finset.mem_attach S q))) ∣ y then
            ∏ q ∈ S.attach, (g q (Finset.mem_attach S q) : ℝ) ^ (c q.1) else 0 := by
        rw [Finset.prod_attach S.attach (fun q =>
          if q.1 ^ (g q (Finset.mem_attach S q)) ∣ y then
            (g q (Finset.mem_attach S q) : ℝ) ^ (c q.1) else 0)]
        by_cases h_all : ∀ q ∈ S.attach, q.1 ^ (g q (Finset.mem_attach S q)) ∣ y
        · have hdvd_prod : (∏ q ∈ S.attach, q.1 ^ (g q (Finset.mem_attach S q))) ∣ y := by
            have hgen : ∀ T : Finset ↥S, (∀ q ∈ T, q.1 ^ (g q (Finset.mem_attach S q)) ∣ y) →
                (∏ q ∈ T, q.1 ^ (g q (Finset.mem_attach S q))) ∣ y := by
              intro T
              induction T using Finset.induction_on with
              | empty => intro _; simp
              | @insert q T hqT ihT =>
                intro hT
                rw [Finset.prod_insert hqT]
                have hcop : Nat.Coprime (q.1 ^ (g q (Finset.mem_attach S q)))
                    (∏ r ∈ T, r.1 ^ (g r (Finset.mem_attach S r))) := by
                  refine Nat.Coprime.prod_right fun r hr => ?_
                  have hq' := hP_prime q.1 (hS_sub f q.2)
                  have hr' := hP_prime r.1 (hS_sub f r.2)
                  have hne : q.1 ≠ r.1 := fun heq => hqT (Subtype.ext heq ▸ hr)
                  exact ((Nat.coprime_primes hq' hr').mpr hne).pow _ _
                exact hcop.mul_dvd_of_dvd_of_dvd (hT q (Finset.mem_insert_self q T))
                  (ihT fun r hr => hT r (Finset.mem_insert_of_mem hr))
            exact hgen S.attach h_all
          rw [if_pos hdvd_prod]
          refine Finset.prod_congr rfl fun q hq => by rw [if_pos (h_all q hq)]
        · push Not at h_all
          obtain ⟨q₀, hq₀, hnot⟩ := h_all
          have hnot_prod : ¬ (∏ q ∈ S.attach, q.1 ^ (g q (Finset.mem_attach S q))) ∣ y := fun hdvd =>
            hnot (dvd_trans (Finset.dvd_prod_of_mem (fun q : ↥S => q.1 ^ (g q (Finset.mem_attach S q))) hq₀) hdvd)
          rw [if_neg hnot_prod]
          exact Finset.prod_eq_zero hq₀ (if_neg hnot)
      exact hprod_attach
    have hdvd_cnt : ∀ D : ℕ, 1 ≤ D →
        (((Finset.Icc 1 n).filter (fun y => D ∣ y)).card : ℝ) ≤ (n : ℝ) / (D : ℝ) := by
      intro D hD
      have hsubD : (Finset.Icc 1 n).filter (fun y => D ∣ y) ⊆ (Finset.Icc 1 (n / D)).image (· * D) := by
        intro y hy
        have hy1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).1
        have hyn := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).2
        have hyD := (Finset.mem_filter.mp hy).2
        refine Finset.mem_image.mpr ⟨y / D, Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hy1 hyD) hD,
          Nat.div_le_div_right hyn⟩, Nat.div_mul_cancel hyD⟩
      have hcardD : ((Finset.Icc 1 n).filter (fun y => D ∣ y)).card ≤ n / D := by
        calc ((Finset.Icc 1 n).filter (fun y => D ∣ y)).card
            ≤ ((Finset.Icc 1 (n / D)).image (· * D)).card := Finset.card_le_card hsubD
          _ ≤ (Finset.Icc 1 (n / D)).card := Finset.card_image_le
          _ = n / D := by simp
      rw [le_div_iff₀ (by exact_mod_cast hD)]
      exact_mod_cast le_trans (Nat.mul_le_mul_right D hcardD) (Nat.div_mul_le_self n D)
    have hsum_swap : ∑ y ∈ Finset.Icc 1 n, ∏ q ∈ S, (y.factorization q : ℝ) ^ (c q) ≤
        (n : ℝ) * ∏ q ∈ S, (∑ e ∈ Finset.Icc 1 E, (e : ℝ) ^ (c q) / (q : ℝ) ^ e) := by
      calc ∑ y ∈ Finset.Icc 1 n, ∏ q ∈ S, (y.factorization q : ℝ) ^ (c q)
          ≤ ∑ y ∈ Finset.Icc 1 n, ∑ g ∈ S.attach.pi (fun _ => Finset.Icc 1 E),
              (if (∏ q ∈ S.attach, q.1 ^ (g q (Finset.mem_attach S q))) ∣ y then
                ∏ q ∈ S.attach, (g q (Finset.mem_attach S q) : ℝ) ^ (c q.1) else 0) :=
            Finset.sum_le_sum fun y hy => hprod_bound y hy
        _ = ∑ g ∈ S.attach.pi (fun _ => Finset.Icc 1 E),
              ∑ y ∈ Finset.Icc 1 n,
                (if (∏ q ∈ S.attach, q.1 ^ (g q (Finset.mem_attach S q))) ∣ y then
                  ∏ q ∈ S.attach, (g q (Finset.mem_attach S q) : ℝ) ^ (c q.1) else 0) := Finset.sum_comm
        _ ≤ ∑ g ∈ S.attach.pi (fun _ => Finset.Icc 1 E),
              ((n : ℝ) / ((∏ q ∈ S.attach, q.1 ^ (g q (Finset.mem_attach S q)) : ℕ) : ℝ)) *
                ∏ q ∈ S.attach, (g q (Finset.mem_attach S q) : ℝ) ^ (c q.1) := by
            refine Finset.sum_le_sum fun g _ => ?_
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => by positivity)
            refine hdvd_cnt _ (Finset.prod_pos fun (q : ↥S) _ => pow_pos (hP_prime q.1 (hS_sub f q.2)).pos _)
        _ = (n : ℝ) * ∑ g ∈ S.attach.pi (fun _ => Finset.Icc 1 E),
              ∏ q ∈ S.attach, ((g q (Finset.mem_attach S q) : ℝ) ^ (c q.1) /
                (q.1 : ℝ) ^ (g q (Finset.mem_attach S q))) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun g _ => ?_
            push_cast
            rw [div_mul_eq_mul_div, mul_div_assoc, ← Finset.prod_div_distrib]
        _ = (n : ℝ) * ∏ q ∈ S, (∑ e ∈ Finset.Icc 1 E, (e : ℝ) ^ (c q) / (q : ℝ) ^ e) := by
            congr 1
            rw [← Finset.prod_attach S (fun q => ∑ e ∈ Finset.Icc 1 E, (e : ℝ) ^ (c q) / (q : ℝ) ^ e),
              Finset.prod_sum]
            refine Finset.sum_congr rfl fun g _ => ?_
            exact (Finset.prod_attach S.attach (fun q =>
              (g q (Finset.mem_attach S q) : ℝ) ^ (c q.1) /
                (q.1 : ℝ) ^ (g q (Finset.mem_attach S q)))).symm
    have hprod_prime_bound :
        (∏ q ∈ S, (∑ e ∈ Finset.Icc 1 E, (e : ℝ) ^ (c q) / (q : ℝ) ^ e)) *
          ∏ q ∈ S, (Real.log (q : ℝ)) ^ (c q) ≤
        (6 * (4 * k : ℝ) ^ k) ^ k * (Real.log (M : ℝ)) ^ (k - S.card) *
          ∏ q ∈ S, (Real.log (q : ℝ) / (q : ℝ)) := by
      rw [← Finset.prod_mul_distrib]
      have h1 : ∀ q ∈ S,
          (∑ e ∈ Finset.Icc 1 E, (e : ℝ) ^ (c q) / (q : ℝ) ^ e) * (Real.log (q : ℝ)) ^ (c q) ≤
          (6 * (4 * k : ℝ) ^ k) * (Real.log (M : ℝ)) ^ (c q - 1) * (Real.log (q : ℝ) / (q : ℝ)) := by
        intro q hqS
        have hq' := hP_prime q (hS_sub f hqS)
        have hqM := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hS_sub f hqS)).1).2
        have hsum_e := sum_pow_div_prime_pow_le k hk (c q) (hc_pos f q hqS) (hc_le f q) hq'.two_le (E := E)
        have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq'.one_lt.le)
        have hlog_pow : (Real.log (q : ℝ)) ^ (c q) =
            (Real.log (q : ℝ)) ^ (c q - 1) * Real.log (q : ℝ) := by
          rw [← pow_succ, Nat.sub_add_cancel (hc_pos f q hqS)]
        have hlog_le : (Real.log (q : ℝ)) ^ (c q - 1) ≤ (Real.log (M : ℝ)) ^ (c q - 1) :=
          pow_le_pow_left₀ hlogq_nn (Real.log_le_log (Nat.cast_pos.mpr hq'.pos) (by exact_mod_cast hqM)) _
        calc (∑ e ∈ Finset.Icc 1 E, (e : ℝ) ^ (c q) / (q : ℝ) ^ e) * (Real.log (q : ℝ)) ^ (c q)
            ≤ (6 * (4 * k : ℝ) ^ k / (q : ℝ)) * (Real.log (q : ℝ)) ^ (c q) :=
              mul_le_mul_of_nonneg_right hsum_e (pow_nonneg hlogq_nn _)
          _ = (6 * (4 * k : ℝ) ^ k) * (Real.log (q : ℝ)) ^ (c q - 1) * (Real.log (q : ℝ) / (q : ℝ)) := by
              rw [hlog_pow]; ring
          _ ≤ (6 * (4 * k : ℝ) ^ k) * (Real.log (M : ℝ)) ^ (c q - 1) * (Real.log (q : ℝ) / (q : ℝ)) := by
              refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hlogq_nn (Nat.cast_nonneg _))
              exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
      have hprod_le : ∏ q ∈ S, (∑ e ∈ Finset.Icc 1 E, (e : ℝ) ^ (c q) / (q : ℝ) ^ e) * (Real.log (q : ℝ)) ^ (c q) ≤
          ∏ q ∈ S, ((6 * (4 * k : ℝ) ^ k) * (Real.log (M : ℝ)) ^ (c q - 1) * (Real.log (q : ℝ) / (q : ℝ))) :=
        Finset.prod_le_prod (fun q hq => mul_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
          (pow_nonneg (Real.log_nonneg (by exact_mod_cast (hP_prime q (hS_sub f hq)).one_lt.le)) _)) h1
      have hprod_split :
          ∏ q ∈ S, ((6 * (4 * k : ℝ) ^ k) * (Real.log (M : ℝ)) ^ (c q - 1) * (Real.log (q : ℝ) / (q : ℝ))) =
          ((6 * (4 * k : ℝ) ^ k) ^ S.card * (Real.log (M : ℝ)) ^ (∑ q ∈ S, (c q - 1))) *
            ∏ q ∈ S, (Real.log (q : ℝ) / (q : ℝ)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
      rw [hprod_split] at hprod_le
      have hS_le_k : S.card ≤ k := by
        calc S.card = ∑ _ ∈ S, 1 := by simp
          _ ≤ ∑ q ∈ S, c q := Finset.sum_le_sum fun q hq => hc_pos f q hq
          _ = k := hc_sum f
      have hconst_pow : (6 * (4 * k : ℝ) ^ k) ^ S.card ≤ (6 * (4 * k : ℝ) ^ k) ^ k := by
        refine pow_le_pow_right₀ ?_ hS_le_k
        have : (1 : ℝ) ≤ (4 * k : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ 4 * k))
        linarith
      have hsum_c1 : ∑ q ∈ S, (c q - 1) = k - S.card := by
        have h1 : ∑ q ∈ S, (c q - 1 + 1) = ∑ q ∈ S, c q :=
          Finset.sum_congr rfl fun q hq => Nat.sub_add_cancel (hc_pos f q hq)
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hc_sum f] at h1
        omega
      rw [hsum_c1] at hprod_le
      refine le_trans hprod_le ?_
      refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun q hq =>
        div_nonneg (Real.log_nonneg (by exact_mod_cast (hP_prime q (hS_sub f hq)).one_lt.le)) (Nat.cast_nonneg _))
      exact mul_le_mul_of_nonneg_right hconst_pow (pow_nonneg hlogM_nn _)
    calc ∑ y ∈ Finset.Icc 1 n, ∏ i : Fin k, ((y.factorization (f i).1 : ℝ) * Real.log ((f i).1 : ℝ))
        = (∑ y ∈ Finset.Icc 1 n, ∏ q ∈ S, (y.factorization q : ℝ) ^ (c q)) *
            ∏ q ∈ S, (Real.log (q : ℝ)) ^ (c q) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl hprod_fib
      _ ≤ ((n : ℝ) * ∏ q ∈ S, (∑ e ∈ Finset.Icc 1 E, (e : ℝ) ^ (c q) / (q : ℝ) ^ e)) *
            ∏ q ∈ S, (Real.log (q : ℝ)) ^ (c q) :=
          mul_le_mul_of_nonneg_right hsum_swap (Finset.prod_nonneg fun q hq =>
            pow_nonneg (Real.log_nonneg (by exact_mod_cast (hP_prime q (hS_sub f hq)).one_lt.le)) _)
      _ = (n : ℝ) * ((∏ q ∈ S, (∑ e ∈ Finset.Icc 1 E, (e : ℝ) ^ (c q) / (q : ℝ) ^ e)) *
            ∏ q ∈ S, (Real.log (q : ℝ)) ^ (c q)) := by ring
      _ ≤ (n : ℝ) * ((6 * (4 * k : ℝ) ^ k) ^ k * (Real.log (M : ℝ)) ^ (k - S.card) *
            ∏ q ∈ S, (Real.log (q : ℝ) / (q : ℝ))) :=
          mul_le_mul_of_nonneg_left hprod_prime_bound (Nat.cast_nonneg _)
      _ = (n : ℝ) * (6 * (4 * k : ℝ) ^ k) ^ k * (Real.log (M : ℝ)) ^ (k - S.card) *
            ∏ q ∈ S, (Real.log (q : ℝ) / (q : ℝ)) := by ring
  -- Now sum hterm_f over all f : Fin k → ↥P, grouping by SOf f ∈ P.powerset.filter (·.card ≤ k)
  let Targets := P.powerset.filter (fun S => S.card ≤ k)
  have hS_target : ∀ f : Fin k → ↥P, SOf f ∈ Targets := fun f => by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hS_sub f), ?_⟩
    calc (SOf f).card ≤ ∑ _ ∈ SOf f, 1 := by simp
      _ ≤ ∑ q ∈ SOf f, cOf f q := Finset.sum_le_sum fun q hq => hc_pos f q hq
      _ = k := hc_sum f
  have hfiber_card : ∀ S ∈ Targets,
      (Finset.univ.filter (fun f : Fin k → ↥P => SOf f = S)).card ≤ k ^ k := by
    intro S hS
    have hSk : S.card ≤ k := (Finset.mem_filter.mp hS).2
    by_cases hSne : S.Nonempty
    · let s₀ : ↥S := ⟨hSne.choose, hSne.choose_spec⟩
      let mapF : (Fin k → ↥P) → (Fin k → ↥S) := fun f i =>
        if h : SOf f = S then ⟨(f i).1, h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
        else s₀
      have hinj : Set.InjOn mapF (Finset.univ.filter (fun f : Fin k → ↥P => SOf f = S)) := by
        intro f₁ hf₁ f₂ hf₂ heq
        have h1 : SOf f₁ = S := (Finset.mem_filter.mp hf₁).2
        have h2 : SOf f₂ = S := (Finset.mem_filter.mp hf₂).2
        funext i
        have hi := congrFun heq i
        simp only [mapF, h1, h2, dif_pos] at hi
        exact Subtype.ext (congrArg (Subtype.val : ↥S → ℕ) hi)
      calc (Finset.univ.filter (fun f : Fin k → ↥P => SOf f = S)).card
          ≤ (Finset.univ : Finset (Fin k → ↥S)).card :=
            Finset.card_le_card_of_injOn mapF (fun _ _ => Finset.mem_univ _) hinj
        _ = S.card ^ k := by simp
        _ ≤ k ^ k := Nat.pow_le_pow_left hSk k
    · have hemp : Finset.univ.filter (fun f : Fin k → ↥P => SOf f = S) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro f _ heq
        exact hSne (heq ▸ ⟨(f ⟨0, hk⟩).1, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le _
  have hlog_sum : ∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ) ≤ 2 * Real.log (M : ℝ) :=
    sum_log_div_prime_le (by omega)
  have hTargets_sum : ∑ S ∈ Targets,
      (Real.log (M : ℝ)) ^ (k - S.card) * ∏ q ∈ S, (Real.log (q : ℝ) / (q : ℝ)) ≤
      ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k * (Real.log (M : ℝ)) ^ k := by
    have hsplit_T : Targets = (Finset.range (k + 1)).biUnion (fun m => P.powerset.filter (·.card = m)) := by
      ext S
      simp only [Targets, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun h => ⟨S.card, Nat.lt_succ_of_le h.2, h.1, rfl⟩,
        fun ⟨m, hm, hSP, hcm⟩ => ⟨hSP, hcm ▸ Nat.lt_succ_iff.mp hm⟩⟩
    have hdisj_T : (Finset.range (k + 1) : Set ℕ).PairwiseDisjoint
        (fun m => P.powerset.filter (·.card = m)) := by
      intro m₁ _ m₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro S h₁ h₂
      exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
    rw [hsplit_T, Finset.sum_biUnion hdisj_T]
    calc ∑ m ∈ Finset.range (k + 1), ∑ S ∈ P.powerset.filter (·.card = m),
            (Real.log (M : ℝ)) ^ (k - S.card) * ∏ q ∈ S, (Real.log (q : ℝ) / (q : ℝ))
        = ∑ m ∈ Finset.range (k + 1), (Real.log (M : ℝ)) ^ (k - m) *
            ∑ S ∈ P.powerset.filter (·.card = m), ∏ q ∈ S, (Real.log (q : ℝ) / (q : ℝ)) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S hS => ?_
          rw [(Finset.mem_filter.mp hS).2]
      _ ≤ ∑ m ∈ Finset.range (k + 1), (Real.log (M : ℝ)) ^ (k - m) * (2 * Real.log (M : ℝ)) ^ m := by
          refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ (pow_nonneg hlogM_nn _)
          have h1 := sum_pow_finset_prod_le (fun q => Real.log (q : ℝ) / (q : ℝ))
            (fun q hq => div_nonneg (Real.log_nonneg (by exact_mod_cast (hP_prime q hq).one_lt.le))
              (Nat.cast_nonneg _)) m
          exact le_trans h1 (pow_le_pow_left₀ (Finset.sum_nonneg fun q hq =>
            div_nonneg (Real.log_nonneg (by exact_mod_cast (hP_prime q hq).one_lt.le))
              (Nat.cast_nonneg _)) hlog_sum m)
      _ ≤ ∑ m ∈ Finset.range (k + 1), (2 : ℝ) ^ k * (Real.log (M : ℝ)) ^ k := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm_le : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          rw [mul_pow, ← mul_assoc, mul_comm ((Real.log (M : ℝ)) ^ (k - m)), mul_assoc,
            ← pow_add, Nat.sub_add_cancel hm_le]
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hlogM_nn k)
          exact pow_le_pow_right₀ (by norm_num) hm_le
      _ = ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k * (Real.log (M : ℝ)) ^ k := by
          simp [mul_assoc]
  calc ∑ y ∈ Finset.Icc 1 n, (Real.log (smoothPart M y : ℝ)) ^ k
      = ∑ y ∈ Finset.Icc 1 n, ∑ f : Fin k → ↥P,
          ∏ i : Fin k, ((y.factorization (f i).1 : ℝ) * Real.log ((f i).1 : ℝ)) :=
        Finset.sum_congr rfl hpow_expand
    _ = ∑ f : Fin k → ↥P, ∑ y ∈ Finset.Icc 1 n,
          ∏ i : Fin k, ((y.factorization (f i).1 : ℝ) * Real.log ((f i).1 : ℝ)) := Finset.sum_comm
    _ ≤ ∑ f : Fin k → ↥P,
          ((n : ℝ) * (6 * (4 * k : ℝ) ^ k) ^ k * (Real.log (M : ℝ)) ^ (k - (SOf f).card) *
            ∏ q ∈ SOf f, (Real.log (q : ℝ) / (q : ℝ))) := Finset.sum_le_sum fun f _ => hterm_f f
    _ = ∑ S ∈ Targets, ∑ _ ∈ Finset.univ.filter (fun f : Fin k → ↥P => SOf f = S),
          ((n : ℝ) * (6 * (4 * k : ℝ) ^ k) ^ k * (Real.log (M : ℝ)) ^ (k - S.card) *
            ∏ q ∈ S, (Real.log (q : ℝ) / (q : ℝ))) := by
        rw [← Finset.sum_fiberwise_of_maps_to (fun f _ => hS_target f)]
        refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun f hf => ?_
        rw [(Finset.mem_filter.mp hf).2]
    _ ≤ ∑ S ∈ Targets,
          ((k : ℝ) ^ k * ((n : ℝ) * (6 * (4 * k : ℝ) ^ k) ^ k * (Real.log (M : ℝ)) ^ (k - S.card) *
            ∏ q ∈ S, (Real.log (q : ℝ) / (q : ℝ)))) := by
        refine Finset.sum_le_sum fun S hS => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right (by exact_mod_cast hfiber_card S hS) ?_
        refine mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity))
          (pow_nonneg hlogM_nn _)) (Finset.prod_nonneg fun q hq =>
            div_nonneg (Real.log_nonneg (by exact_mod_cast (hP_prime q (Finset.mem_powerset.mp
              (Finset.mem_filter.mp hS).1 hq)).one_lt.le)) (Nat.cast_nonneg _))
    _ = ((n : ℝ) * (k : ℝ) ^ k * (6 * (4 * k : ℝ) ^ k) ^ k) *
          ∑ S ∈ Targets, (Real.log (M : ℝ)) ^ (k - S.card) * ∏ q ∈ S, (Real.log (q : ℝ) / (q : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => by ring
    _ ≤ ((n : ℝ) * (k : ℝ) ^ k * (6 * (4 * k : ℝ) ^ k) ^ k) *
          (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k * (Real.log (M : ℝ)) ^ k) :=
        mul_le_mul_of_nonneg_left hTargets_sum (by positivity)
    _ = (n : ℝ) * momentConst k * (Real.log (M : ℝ)) ^ k := by
        unfold momentConst
        ring

lemma card_Icc_smoothPart_ge_pow_le (M n k : ℕ) (hM : 2 ≤ M) (hn : 1 ≤ n) (hk : 1 ≤ k)
    {C : ℝ} (hC : 0 < C) :
    (((Finset.Icc 1 n).filter (fun y => C * Real.log (M : ℝ) ≤ Real.log (smoothPart M y : ℝ))).card : ℝ) ≤
      (n : ℝ) * momentConst k / C ^ k := by
  let F := (Finset.Icc 1 n).filter (fun y => C * Real.log (M : ℝ) ≤ Real.log (smoothPart M y : ℝ))
  have hlogM : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  have hterm : ∀ y ∈ F, (C * Real.log (M : ℝ)) ^ k ≤ (Real.log (smoothPart M y : ℝ)) ^ k := by
    intro y hy
    exact pow_le_pow_left₀ (by positivity) (Finset.mem_filter.mp hy).2 k
  have hsum_F : (F.card : ℝ) * (C * Real.log (M : ℝ)) ^ k ≤
      (n : ℝ) * momentConst k * (Real.log (M : ℝ)) ^ k := by
    calc (F.card : ℝ) * (C * Real.log (M : ℝ)) ^ k
        = ∑ _ ∈ F, (C * Real.log (M : ℝ)) ^ k := by simp
      _ ≤ ∑ y ∈ F, (Real.log (smoothPart M y : ℝ)) ^ k := Finset.sum_le_sum hterm
      _ ≤ ∑ y ∈ Finset.Icc 1 n, (Real.log (smoothPart M y : ℝ)) ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun y _ _ =>
            pow_nonneg (Real.log_nonneg (by exact_mod_cast smoothPart_pos M y)) k
      _ ≤ (n : ℝ) * momentConst k * (Real.log (M : ℝ)) ^ k :=
          sum_Icc_log_smoothPart_pow_le M n k hM hn hk
  have hpos_pow : 0 < C ^ k * (Real.log (M : ℝ)) ^ k := by positivity
  rw [mul_pow, ← mul_assoc] at hsum_F
  have hle_div : (F.card : ℝ) * C ^ k ≤ (n : ℝ) * momentConst k := by
    have : (F.card : ℝ) * C ^ k * (Real.log (M : ℝ)) ^ k ≤
        ((n : ℝ) * momentConst k) * (Real.log (M : ℝ)) ^ k := hsum_F
    exact le_of_mul_le_mul_right this (pow_pos hlogM k)
  exact (le_div_iff₀ (pow_pos hC k)).mpr hle_div

lemma card_range_forall_not_coprime {L : ℕ} (Q : Fin L → ℕ)
    (hQpos : ∀ j, 0 < Q j) (hQcop : ∀ i j, i ≠ j → Nat.Coprime (Q i) (Q j))
    (S : Finset (Fin L)) :
    (((Finset.range (∏ j ∈ S, Q j)).filter (fun y => ∀ j ∈ S, ¬ Nat.Coprime y (Q j))).card : ℝ) =
      ∏ j ∈ S, ((Q j : ℝ) - ((Q j).totient : ℝ)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha_not ih =>
    have ha_pos : 0 < Q a := hQpos a
    let QS := ∏ j ∈ S, Q j
    have hQS_pos : 0 < QS := Finset.prod_pos fun j _ => hQpos j
    have hcop_aS : Nat.Coprime (Q a) QS :=
      Nat.Coprime.prod_right fun j hj => hQcop a j (fun heq => ha_not (heq ▸ hj))
    let Fa := (Finset.range (Q a)).filter (fun u => ¬ Nat.Coprime u (Q a))
    let FS := (Finset.range QS).filter (fun v => ∀ j ∈ S, ¬ Nat.Coprime v (Q j))
    let F := (Finset.range (Q a * QS)).filter (fun y => ∀ j ∈ insert a S, ¬ Nat.Coprime y (Q j))
    have hbij : F.card = (Fa ×ˢ FS).card := by
      refine Finset.card_bij (fun y _ => (y % Q a, y % QS)) ?_ ?_ ?_
      · intro y hy
        have hy_range := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
        have hy_prop := (Finset.mem_filter.mp hy).2
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt y ha_pos), ?_⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt y hQS_pos), ?_⟩⟩
        · intro hcop
          apply hy_prop a (Finset.mem_insert_self a S)
          have hdec : y = y % Q a + Q a * (y / Q a) := by linarith [Nat.div_add_mod' y (Q a)]
          rw [hdec]
          exact (Nat.coprime_add_mul_left_left (y % Q a) (Q a) (y / Q a)).mpr hcop
        · intro j hjS hcop
          apply hy_prop j (Finset.mem_insert_of_mem hjS)
          have hj_dvd : Q j ∣ QS := Finset.dvd_prod_of_mem _ hjS
          obtain ⟨m, hm⟩ := hj_dvd
          have hdec : y = y % QS + Q j * (m * (y / QS)) := by
            calc y = y / QS * QS + y % QS := (Nat.div_add_mod' y QS).symm
              _ = y % QS + Q j * (m * (y / QS)) := by rw [hm]; ring
          rw [hdec]
          exact (Nat.coprime_add_mul_left_left (y % QS) (Q j) (m * (y / QS))).mpr hcop
      · intro y₁ hy₁ y₂ hy₂ heq
        have hy₁_lt := Finset.mem_range.mp (Finset.mem_filter.mp hy₁).1
        have hy₂_lt := Finset.mem_range.mp (Finset.mem_filter.mp hy₂).1
        have hmod_a : y₁ % Q a = y₂ % Q a := congrArg Prod.fst heq
        have hmod_S : y₁ % QS = y₂ % QS := congrArg Prod.snd heq
        have heq_of_le : ∀ u v : ℕ, u ≤ v → u < Q a * QS → v < Q a * QS →
            u % Q a = v % Q a → u % QS = v % QS → u = v := by
          intro u v huv _ hv_lt hmu hmv
          have hdvd_a : Q a ∣ v - u := (Nat.modEq_iff_dvd' huv).mp hmu
          have hdvd_S : QS ∣ v - u := (Nat.modEq_iff_dvd' huv).mp hmv
          have hdvd_prod : Q a * QS ∣ v - u := hcop_aS.mul_dvd_of_dvd_of_dvd hdvd_a hdvd_S
          have hdiff_zero : v - u = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_prod (by omega)
          omega
        by_cases hle : y₁ ≤ y₂
        · exact heq_of_le y₁ y₂ hle hy₁_lt hy₂_lt hmod_a hmod_S
        · exact (heq_of_le y₂ y₁ (le_of_not_ge hle) hy₂_lt hy₁_lt hmod_a.symm hmod_S.symm).symm
      · rintro ⟨u, v⟩ huv
        obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
        have hu_lt := Finset.mem_range.mp (Finset.mem_filter.mp hu).1
        have hu_nc := (Finset.mem_filter.mp hu).2
        have hv_lt := Finset.mem_range.mp (Finset.mem_filter.mp hv).1
        have hv_nc := (Finset.mem_filter.mp hv).2
        let cr := Nat.chineseRemainder hcop_aS u v
        let y := cr.1 % (Q a * QS)
        have hy_lt : y < Q a * QS := Nat.mod_lt _ (Nat.mul_pos ha_pos hQS_pos)
        have hy_mod_a : y % Q a = u := by
          have h1 : y ≡ cr.1 [MOD Q a] := Nat.mod_modEq cr.1 (Q a * QS) |>.of_dvd (dvd_mul_right _ _)
          have h2 : cr.1 ≡ u [MOD Q a] := cr.2.1
          have h3 : y % Q a = u % Q a := h1.trans h2
          rwa [Nat.mod_eq_of_lt hu_lt] at h3
        have hy_mod_S : y % QS = v := by
          have h1 : y ≡ cr.1 [MOD QS] := Nat.mod_modEq cr.1 (Q a * QS) |>.of_dvd (dvd_mul_left _ _)
          have h2 : cr.1 ≡ v [MOD QS] := cr.2.2
          have h3 : y % QS = v % QS := h1.trans h2
          rwa [Nat.mod_eq_of_lt hv_lt] at h3
        refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hy_lt, ?_⟩, Prod.ext hy_mod_a hy_mod_S⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hjS
        · intro hcop
          apply hu_nc
          have hdec : y = y % Q j + Q j * (y / Q j) := by linarith [Nat.div_add_mod' y (Q j)]
          rw [hdec, hy_mod_a] at hcop
          exact (Nat.coprime_add_mul_left_left u (Q j) (y / Q j)).mp hcop
        · intro hcop
          apply hv_nc j hjS
          have hj_dvd : Q j ∣ QS := Finset.dvd_prod_of_mem _ hjS
          obtain ⟨m, hm⟩ := hj_dvd
          have hdec : y = y % QS + Q j * (m * (y / QS)) := by
            calc y = y / QS * QS + y % QS := (Nat.div_add_mod' y QS).symm
              _ = y % QS + Q j * (m * (y / QS)) := by rw [hm]; ring
          rw [hdec, hy_mod_S] at hcop
          exact (Nat.coprime_add_mul_left_left v (Q j) (m * (y / QS))).mp hcop
    have hFa_card : Fa.card = Q a - (Q a).totient := by
      let Fc := (Finset.range (Q a)).filter (fun u => Nat.Coprime u (Q a))
      have htot : Fc.card = (Q a).totient := by
        rw [Nat.totient_eq_card_coprime]
        congr 1; ext u; simp only [Fc, Finset.mem_filter, Finset.mem_range]; rw [Nat.coprime_comm]
      have hdisj : Disjoint Fc Fa := by
        rw [Finset.disjoint_left]
        intro u h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hunion : Fc ∪ Fa = Finset.range (Q a) := by
        ext u
        simp only [Fc, Fa, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
        tauto
      have hsum_card : Fc.card + Fa.card = Q a := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
      omega
    rw [Finset.prod_insert ha_not, Finset.prod_insert ha_not]
    change (F.card : ℝ) = ((Q a : ℝ) - ((Q a).totient : ℝ)) *
      ∏ j ∈ S, ((Q j : ℝ) - ((Q j).totient : ℝ))
    rw [hbij, Finset.card_product, Nat.cast_mul, hFa_card,
      Nat.cast_sub (Nat.totient_le (Q a)), ih]

lemma card_Icc_forall_not_coprime_le {N L : ℕ} (Q : Fin L → ℕ)
    (hQpos : ∀ j, 0 < Q j) (hQcop : ∀ i j, i ≠ j → Nat.Coprime (Q i) (Q j)) :
    (((Finset.Icc 1 N).filter (fun y => ∀ j : Fin L, ¬ Nat.Coprime y (Q j))).card : ℝ) ≤
      (N : ℝ) * (∏ j : Fin L, (1 - ((Q j).totient : ℝ) / (Q j : ℝ))) +
      ((∏ j : Fin L, Q j : ℕ) : ℝ) := by
  classical
  let Ptot := ∏ j : Fin L, Q j
  have hPpos : 0 < Ptot := Finset.prod_pos fun j _ => hQpos j
  let R := (Finset.range Ptot).filter (fun r => ∀ j : Fin L, ¬ Nat.Coprime r (Q j))
  let F := (Finset.Icc 1 N).filter (fun y => ∀ j : Fin L, ¬ Nat.Coprime y (Q j))
  have hR_card : (R.card : ℝ) = ∏ j : Fin L, ((Q j : ℝ) - ((Q j).totient : ℝ)) := by
    simpa [R] using card_range_forall_not_coprime Q hQpos hQcop Finset.univ
  have hsub : F ⊆ (Finset.range (N / Ptot + 1)).biUnion (fun k => R.image (fun r => k * Ptot + r)) := by
    intro y hy
    have hyN := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).2
    have hy_prop := (Finset.mem_filter.mp hy).2
    refine Finset.mem_biUnion.mpr ⟨y / Ptot, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hyN)), ?_⟩
    refine Finset.mem_image.mpr ⟨y % Ptot, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt y hPpos), ?_⟩, ?_⟩
    · intro j hcop
      apply hy_prop j
      have hj_dvd : Q j ∣ Ptot := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
      obtain ⟨m, hm⟩ := hj_dvd
      have hdec : y = y % Ptot + Q j * (m * (y / Ptot)) := by
        calc y = y / Ptot * Ptot + y % Ptot := (Nat.div_add_mod' y Ptot).symm
          _ = y % Ptot + Q j * (m * (y / Ptot)) := by rw [hm]; ring
      rw [hdec]
      exact (Nat.coprime_add_mul_left_left (y % Ptot) (Q j) (m * (y / Ptot))).mpr hcop
    · exact Nat.div_add_mod' y Ptot
  have hcard_le : F.card ≤ (N / Ptot + 1) * R.card := by
    calc F.card
        ≤ ((Finset.range (N / Ptot + 1)).biUnion (fun k => R.image (fun r => k * Ptot + r))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ _ ∈ Finset.range (N / Ptot + 1), (R.image (fun r => _ * Ptot + r)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ Finset.range (N / Ptot + 1), R.card :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = (N / Ptot + 1) * R.card := by simp
  have hreal : (F.card : ℝ) ≤ ((N / Ptot : ℕ) : ℝ) * (R.card : ℝ) + (R.card : ℝ) := by
    have : (F.card : ℝ) ≤ (((N / Ptot + 1) * R.card : ℕ) : ℝ) := by exact_mod_cast hcard_le
    push_cast at this
    linarith
  have hdiv : ((N / Ptot : ℕ) : ℝ) ≤ (N : ℝ) / (Ptot : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hPpos)]
    exact_mod_cast Nat.div_mul_le_self N Ptot
  have hRP : (R.card : ℝ) ≤ (Ptot : ℝ) := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range Ptot)
  have hR_div : (R.card : ℝ) / (Ptot : ℝ) = ∏ j : Fin L, (1 - ((Q j).totient : ℝ) / (Q j : ℝ)) := by
    rw [hR_card]
    have hPcast : (Ptot : ℝ) = ∏ j : Fin L, (Q j : ℝ) := by dsimp only [Ptot]; push_cast; rfl
    rw [hPcast, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hj_pos : (0 : ℝ) < (Q j : ℝ) := Nat.cast_pos.mpr (hQpos j)
    field_simp [hj_pos.ne']
  have hmul : ((N / Ptot : ℕ) : ℝ) * (R.card : ℝ) ≤
      (N : ℝ) * (∏ j : Fin L, (1 - ((Q j).totient : ℝ) / (Q j : ℝ))) := by
    calc ((N / Ptot : ℕ) : ℝ) * (R.card : ℝ)
        ≤ ((N : ℝ) / (Ptot : ℝ)) * (R.card : ℝ) := mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg _)
      _ = (N : ℝ) * ((R.card : ℝ) / (Ptot : ℝ)) := by ring
      _ = (N : ℝ) * ∏ j : Fin L, (1 - ((Q j).totient : ℝ) / (Q j : ℝ)) := by rw [hR_div]
  linarith

/-! ## Section 5: Level-1 Block Construction & Inductive `BlockTree` Existence -/

lemma exists_level1_blocks (η : ℝ) (hη : 0 < η) (K : ℕ) (hK : 2 ≤ K) :
    ∃ (Mmax N0 : ℕ), K ≤ Mmax ∧ 1 ≤ N0 ∧
      ∀ n ≥ N0, ∃ C : Finset ℕ,
        C ⊆ Finset.Icc 2 n ∧
        (∀ c ∈ C, K ≤ n / c ∧ n / c ≤ Mmax) ∧
        (∀ c₁ ∈ C, ∀ c₂ ∈ C, ∀ x ∈ Finset.Icc 2 n, c₁ ∣ x → c₂ ∣ x → c₁ = c₂) ∧
        ((Finset.Icc 2 n \ C.biUnion (cone n)).card : ℝ) ≤ η * (n : ℝ) := by
  classical
  let η' : ℝ := η / 5
  have hη' : 0 < η' := by positivity
  -- Choose s ≥ 1 and L ≥ 1 using e^8 < 2^13
  have hexp8_lt : Real.exp 8 < (2 : ℝ) ^ 13 := by
    have h1 : Real.exp 1 < 2.75 := by linarith [Real.exp_one_lt_d9]
    have h8 : Real.exp 8 = (Real.exp 1) ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h8]
    calc (Real.exp 1) ^ 8 < (2.75 : ℝ) ^ 8 := pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
      _ < (2 : ℝ) ^ 13 := by norm_num
  let r0 : ℝ := Real.exp 8 / (2 : ℝ) ^ 13
  have hr0_nn : 0 ≤ r0 := by positivity
  have hr0_lt : r0 < 1 := (div_lt_one (by positivity)).mpr hexp8_lt
  let C_mom : ℝ := (max 0 (Real.log (1 / η')) + 2) * momentConst 13 * (2 : ℝ) ^ 13
  have hCmom_pos : 0 < C_mom := by
    have hm := momentConst_pos (k := 13) (by norm_num)
    have hmax : 0 < max 0 (Real.log (1 / η')) + 2 := by
      have : 0 ≤ max 0 (Real.log (1 / η')) := le_max_left _ _
      linarith
    positivity
  obtain ⟨s₀, hs₀⟩ := exists_pow_lt_of_lt_one (div_pos (by linarith : 0 < η' / 2) hCmom_pos) hr0_lt
  let s : ℕ := s₀ + 1
  have hs1 : 1 ≤ s := by omega
  let L : ℕ := Nat.ceil (max 0 (Real.log (1 / η')) * Real.exp (8 * (s : ℝ))) + 1
  have hL1 : 1 ≤ L := by omega
  have hL_crt : Real.exp (-(L : ℝ) * Real.exp (-8 * (s : ℝ))) ≤ η' := by
    have hceil : max 0 (Real.log (1 / η')) * Real.exp (8 * (s : ℝ)) ≤ (L : ℝ) := by
      have := Nat.le_ceil (max 0 (Real.log (1 / η')) * Real.exp (8 * (s : ℝ)))
      push_cast [L]
      linarith
    have hmul : Real.log (1 / η') ≤ (L : ℝ) * Real.exp (-8 * (s : ℝ)) := by
      have h1 : Real.log (1 / η') * Real.exp (8 * (s : ℝ)) ≤ (L : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le) hceil
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-8 * (s : ℝ))).le
      have hexp_inv : Real.exp (8 * (s : ℝ)) * Real.exp (-8 * (s : ℝ)) = 1 := by
        rw [← Real.exp_add]; simp
      calc Real.log (1 / η')
          = Real.log (1 / η') * (Real.exp (8 * (s : ℝ)) * Real.exp (-8 * (s : ℝ))) := by
            rw [hexp_inv, mul_one]
        _ = (Real.log (1 / η') * Real.exp (8 * (s : ℝ))) * Real.exp (-8 * (s : ℝ)) := by ring
        _ ≤ (L : ℝ) * Real.exp (-8 * (s : ℝ)) := h2
    have hlog_eq : -Real.log (1 / η') = Real.log η' := by
      rw [one_div, Real.log_inv, neg_neg]
    calc Real.exp (-(L : ℝ) * Real.exp (-8 * (s : ℝ)))
        ≤ Real.exp (-Real.log (1 / η')) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (Real.log η') := by rw [hlog_eq]
      _ = η' := Real.exp_log hη'
  have hL_mom : (L : ℝ) * momentConst 13 / ((2 ^ (s - 1) : ℕ) : ℝ) ^ 13 ≤ η' := by
    have hL_le : (L : ℝ) ≤ max 0 (Real.log (1 / η')) * Real.exp (8 * (s : ℝ)) + 2 := by
      have hlt : (Nat.ceil (max 0 (Real.log (1 / η')) * Real.exp (8 * (s : ℝ))) : ℝ) <
          max 0 (Real.log (1 / η')) * Real.exp (8 * (s : ℝ)) + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg (le_max_left _ _) (Real.exp_pos _).le)
      push_cast [L]
      linarith
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp (8 * (s : ℝ)) :=
      Real.one_le_exp (by positivity)
    have hL_le2 : (L : ℝ) ≤ (max 0 (Real.log (1 / η')) + 2) * (Real.exp 8) ^ s := by
      have hpow8 : Real.exp (8 * (s : ℝ)) = (Real.exp 8) ^ s := by
        rw [← Real.exp_nat_mul]; ring_nf
      rw [hpow8] at hL_le hexp_ge1
      nlinarith [le_max_left (0 : ℝ) (Real.log (1 / η'))]
    have hden : ((2 ^ (s - 1) : ℕ) : ℝ) ^ 13 = ((2 : ℝ) ^ 13) ^ s₀ := by
      have hs0_eq : s - 1 = s₀ := by omega
      rw [hs0_eq]
      push_cast
      rw [← pow_mul, ← pow_mul, mul_comm]
    have hs0_pos : (0 : ℝ) < ((2 : ℝ) ^ 13) ^ s₀ := by positivity
    have hpow_s : ((2 : ℝ) ^ 13) ^ s = (2 : ℝ) ^ 13 * ((2 : ℝ) ^ 13) ^ s₀ := by
      dsimp [s]; rw [pow_succ']
    have hlt_mom : (L : ℝ) * momentConst 13 / ((2 ^ (s - 1) : ℕ) : ℝ) ^ 13 < η' := by
      calc (L : ℝ) * momentConst 13 / ((2 ^ (s - 1) : ℕ) : ℝ) ^ 13
          = (L : ℝ) * momentConst 13 * (2 : ℝ) ^ 13 / ((2 : ℝ) ^ 13) ^ s := by
            rw [hden, hpow_s]; ring
        _ ≤ ((max 0 (Real.log (1 / η')) + 2) * (Real.exp 8) ^ s) * momentConst 13 * (2 : ℝ) ^ 13 /
              ((2 : ℝ) ^ 13) ^ s := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL_le2
              (momentConst_pos (k := 13) (by norm_num)).le) (by positivity)
        _ = C_mom * r0 ^ s := by
            dsimp [C_mom, r0]
            rw [div_pow]
            ring
        _ ≤ C_mom * r0 ^ s₀ := by
            refine mul_le_mul_of_nonneg_left ?_ hCmom_pos.le
            dsimp [s]; rw [pow_succ]
            exact mul_le_of_le_one_right (pow_nonneg hr0_nn _) hr0_lt.le
        _ < C_mom * ((η' / 2) / C_mom) := mul_lt_mul_of_pos_left hs₀ hCmom_pos
        _ = η' / 2 := by field_simp [hCmom_pos.ne']
        _ ≤ η' := by linarith
    exact hlt_mom.le
  -- Choose M₀
  obtain ⟨M₁, hM₁_100, hM₁_prod⟩ := exists_prod_one_sub_inv_prime_lt (η' / (K : ℝ)) (by positivity)
  let M₀ : ℕ := max M₁ (max (K + 1) (Nat.ceil (1 / η') + 1))
  have hM₀_100 : 100 ≤ M₀ := le_trans hM₁_100 (le_max_left _ _)
  have hM₀_K : K + 1 ≤ M₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hM₀_eta : 1 ≤ η' * (M₀ : ℝ) := by
    have h1 : 1 / η' ≤ (M₀ : ℝ) := by
      have hceil := Nat.le_ceil (1 / η')
      have hle : Nat.ceil (1 / η') + 1 ≤ M₀ := le_trans (le_max_right _ _) (le_max_right _ _)
      have hle_r : ((Nat.ceil (1 / η') : ℕ) : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast (by omega : Nat.ceil (1 / η') ≤ M₀)
      exact le_trans hceil hle_r
    rw [div_le_iff₀ hη'] at h1
    linarith
  have hM₀_prod : (K : ℝ) * (∏ p ∈ primesUpTo M₀, (1 - 1 / (p : ℝ))) ≤ η' := by
    have hsub_P : primesUpTo M₁ ⊆ primesUpTo M₀ := fun p hp => by
      have hp' := Finset.mem_filter.mp hp
      have hpIcc := Finset.mem_Icc.mp hp'.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpIcc.1, le_trans hpIcc.2 (le_max_left _ _)⟩, hp'.2⟩
    have hprod_le : ∏ p ∈ primesUpTo M₀, (1 - 1 / (p : ℝ)) ≤
        ∏ p ∈ primesUpTo M₁, (1 - 1 / (p : ℝ)) := by
      rw [← Finset.prod_sdiff hsub_P]
      refine mul_le_of_le_one_left ?_ ?_
      · exact Finset.prod_nonneg fun p hp => by
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
          linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp2]
      · refine Finset.prod_le_one (fun p hp => ?_) (fun p hp => ?_)
        · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
            exact_mod_cast (Finset.mem_filter.mp (Finset.sdiff_subset hp)).2.two_le
          linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp2]
        · have hp0 : (0 : ℝ) < 1 / (p : ℝ) := by
            have hp_pos : (0 : ℝ) < (p : ℝ) :=
              Nat.cast_pos.mpr (Finset.mem_filter.mp (Finset.sdiff_subset hp)).2.pos
            positivity
          linarith
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    calc (K : ℝ) * (∏ p ∈ primesUpTo M₀, (1 - 1 / (p : ℝ)))
        ≤ (K : ℝ) * (∏ p ∈ primesUpTo M₁, (1 - 1 / (p : ℝ))) :=
          mul_le_mul_of_nonneg_left hprod_le hKpos.le
      _ ≤ (K : ℝ) * (η' / (K : ℝ)) := mul_le_mul_of_nonneg_left hM₁_prod.le hKpos.le
      _ = η' := by field_simp [hKpos.ne']
  -- Define M j recursively
  let M : ℕ → ℕ := Nat.rec M₀ (fun _ acc => acc ^ (2 ^ s))
  have hM_ge100 : ∀ j, 100 ≤ M j := by
    intro j
    induction j with
    | zero => exact hM₀_100
    | succ j ih =>
      change 100 ≤ (M j) ^ (2 ^ s)
      exact le_trans ih (Nat.le_self_pow (Nat.ne_zero_of_lt (Nat.one_le_two_pow)) (M j))
  have hM_lt : ∀ j, M j < M (j + 1) := by
    intro j
    change M j < (M j) ^ (2 ^ s)
    have h2s : 2 ≤ 2 ^ s := by
      have : 2 ^ 1 ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs1
      omega
    have hMj : 2 ≤ M j := by have := hM_ge100 j; omega
    calc M j = (M j) ^ 1 := (pow_one _).symm
      _ < (M j) ^ 2 := Nat.pow_lt_pow_right (by omega) (by norm_num)
      _ ≤ (M j) ^ (2 ^ s) := Nat.pow_le_pow_right (by omega) h2s
  have hM_mono : Monotone M := monotone_nat_of_le_succ fun j => (hM_lt j).le
  -- Define Q : Fin L → ℕ
  let Q : Fin L → ℕ := fun j => ∏ p ∈ (Finset.Ioc (M j.val) (M (j.val + 1))).filter Nat.Prime, p
  have hQ_pos : ∀ j, 0 < Q j := fun j =>
    Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  have hQ_cop : ∀ i j : Fin L, i ≠ j → Nat.Coprime (Q i) (Q j) := by
    have hlt_cop : ∀ i j : Fin L, i.val < j.val → Nat.Coprime (Q i) (Q j) := by
      intro i j hij
      unfold Q
      refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
      have hp' := (Finset.mem_filter.mp hp).2
      have hq' := (Finset.mem_filter.mp hq).2
      have hp_ub := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
      have hq_lb := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
      have hle_M : M (i.val + 1) ≤ M j.val := hM_mono hij
      exact (Nat.coprime_primes hp' hq').mpr (by omega)
    intro i j hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hlt_cop i j hlt
    · exact (hlt_cop j i hgt).symm
  have hQ_prod_le : ∏ j : Fin L, (1 - ((Q j).totient : ℝ) / (Q j : ℝ)) ≤ η' := by
    have hfactor : ∀ j : Fin L,
        1 - ((Q j).totient : ℝ) / (Q j : ℝ) ≤ Real.exp (-Real.exp (-8 * (s : ℝ))) := by
      intro j
      have htot_eq : ((Q j).totient : ℝ) / (Q j : ℝ) =
          ∏ p ∈ (Finset.Ioc (M j.val) (M (j.val + 1))).filter Nat.Prime, (1 - 1 / (p : ℝ)) :=
        totient_div_eq_prod_of_primes _ (fun p hp => (Finset.mem_filter.mp hp).2)
      have hM_eq : M (j.val + 1) = (M j.val) ^ (2 ^ s) := rfl
      have hge_exp : Real.exp (-8 * (s : ℝ)) ≤ ((Q j).totient : ℝ) / (Q j : ℝ) := by
        rw [htot_eq, hM_eq]
        exact prod_one_sub_inv_prime_Ioc_ge (by have := hM_ge100 j.val; omega) s
      have h1_sub : 1 - ((Q j).totient : ℝ) / (Q j : ℝ) ≤ 1 - Real.exp (-8 * (s : ℝ)) := by linarith
      have hexp_add := Real.add_one_le_exp (-Real.exp (-8 * (s : ℝ)))
      linarith
    calc ∏ j : Fin L, (1 - ((Q j).totient : ℝ) / (Q j : ℝ))
        ≤ ∏ _ : Fin L, Real.exp (-Real.exp (-8 * (s : ℝ))) := by
          refine Finset.prod_le_prod (fun j _ => ?_) (fun j _ => hfactor j)
          have htot_le : ((Q j).totient : ℝ) ≤ (Q j : ℝ) := by exact_mod_cast Nat.totient_le (Q j)
          have hQpos_r : (0 : ℝ) < (Q j : ℝ) := Nat.cast_pos.mpr (hQ_pos j)
          rw [sub_nonneg, div_le_one hQpos_r]
          exact htot_le
      _ = (Real.exp (-Real.exp (-8 * (s : ℝ)))) ^ L := by simp
      _ = Real.exp (-(L : ℝ) * Real.exp (-8 * (s : ℝ))) := by
          rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ η' := hL_crt
  -- Choose Mmax and N0
  let Mmax := M L
  let N0 := max (2 * M L) (Nat.ceil (((K : ℝ) * (primorial M₀ : ℝ) + ((∏ j : Fin L, Q j : ℕ) : ℝ)) / η') + 2)
  have hK_Mmax : K ≤ Mmax := by
    have : M₀ ≤ M L := hM_mono (Nat.zero_le L)
    omega
  refine ⟨Mmax, N0, hK_Mmax, le_trans (by
    have := hM_ge100 L
    omega : 1 ≤ 2 * M L) (le_max_left _ _), ?_⟩
  intro n hn
  have hn_2M : 2 * M L ≤ n := le_trans (le_max_left _ _) hn
  have hn_err : (K : ℝ) * (primorial M₀ : ℝ) + ((∏ j : Fin L, Q j : ℕ) : ℝ) ≤ η' * (n : ℝ) := by
    have hceil := Nat.le_ceil (((K : ℝ) * (primorial M₀ : ℝ) + ((∏ j : Fin L, Q j : ℕ) : ℝ)) / η')
    have hle : (Nat.ceil (((K : ℝ) * (primorial M₀ : ℝ) + ((∏ j : Fin L, Q j : ℕ) : ℝ)) / η') : ℝ) ≤ (n : ℝ) := by
      have hnat : Nat.ceil (((K : ℝ) * (primorial M₀ : ℝ) + ((∏ j : Fin L, Q j : ℕ) : ℝ)) / η') ≤ n := by
        have hN : Nat.ceil (((K : ℝ) * (primorial M₀ : ℝ) + ((∏ j : Fin L, Q j : ℕ) : ℝ)) / η') ≤ N0 :=
          le_trans (Nat.le_add_right _ 2) (le_max_right _ _)
        exact le_trans hN hn
      exact_mod_cast hnat
    have hdiv := (div_le_iff₀ hη').mp (le_trans hceil hle)
    linarith
  let layer : Fin L → Finset ℕ := fun j =>
    (Finset.Icc 2 n).filter (fun a =>
      IsRough (M (j.val + 1)) a ∧
      n / M (j.val + 1) < a ∧
      a ≤ n / K ∧
      ∀ i : Fin L, j.val < i.val → roughPart (M (i.val + 1)) a ≤ n / M (i.val + 1))
  let C : Finset ℕ := (Finset.univ : Finset (Fin L)).biUnion layer
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · -- C ⊆ Finset.Icc 2 n
    intro c hc
    obtain ⟨j, _, hcj⟩ := Finset.mem_biUnion.mp hc
    exact (Finset.mem_filter.mp hcj).1
  · -- ∀ c ∈ C, K ≤ n / c ∧ n / c ≤ Mmax
    intro c hc
    obtain ⟨j, _, hcj⟩ := Finset.mem_biUnion.mp hc
    have hmem := Finset.mem_filter.mp hcj
    have hc2 : 2 ≤ c := (Finset.mem_Icc.mp hmem.1).1
    have hc_gt := hmem.2.2.1
    have hc_leK := hmem.2.2.2.1
    constructor
    · exact Nat.le_div_iff_mul_le (by omega) |>.mpr (by
        calc K * c ≤ K * (n / K) := Nat.mul_le_mul_left K hc_leK
          _ ≤ n := Nat.mul_div_le n K)
    · have hlt_Mj : n / c < M (j.val + 1) := by
        by_contra hge
        rw [not_lt] at hge
        have h1 : c * M (j.val + 1) ≤ n := by
          calc c * M (j.val + 1) ≤ c * (n / c) := Nat.mul_le_mul_left c hge
            _ ≤ n := Nat.mul_div_le n c
        have h2 : n < (n / M (j.val + 1) + 1) * M (j.val + 1) := by
          have := Nat.lt_div_mul_add (by have := hM_ge100 (j.val + 1); omega : 0 < M (j.val + 1)) (a := n)
          linarith
        have h3 : (n / M (j.val + 1) + 1) * M (j.val + 1) ≤ c * M (j.val + 1) :=
          Nat.mul_le_mul_right _ hc_gt
        omega
      exact le_trans hlt_Mj.le (hM_mono j.isLt)
  · -- Pairwise cone disjointness
    intro c₁ hc₁ c₂ hc₂ x hx hc₁x hc₂x
    obtain ⟨j₁, _, hcj₁⟩ := Finset.mem_biUnion.mp hc₁
    obtain ⟨j₂, _, hcj₂⟩ := Finset.mem_biUnion.mp hc₂
    have hm₁ := Finset.mem_filter.mp hcj₁
    have hm₂ := Finset.mem_filter.mp hcj₂
    have hx2 := (Finset.mem_Icc.mp hx).1
    have hxn := (Finset.mem_Icc.mp hx).2
    have hx0 : x ≠ 0 := by omega
    obtain ⟨s₁, hs₁_eq⟩ := hc₁x
    obtain ⟨s₂, hs₂_eq⟩ := hc₂x
    have hs₁_pos : 0 < s₁ := by
      by_contra hs0
      have : s₁ = 0 := by omega
      subst this; omega
    have hs₂_pos : 0 < s₂ := by
      by_contra hs0
      have : s₂ = 0 := by omega
      subst this; omega
    have hc₁_lt : n / c₁ < M (j₁.val + 1) := by
      by_contra hge
      rw [not_lt] at hge
      have h1 : c₁ * M (j₁.val + 1) ≤ n := le_trans (Nat.mul_le_mul_left c₁ hge) (Nat.mul_div_le n c₁)
      have h2 : n < (n / M (j₁.val + 1) + 1) * M (j₁.val + 1) := by
        have := Nat.lt_div_mul_add (by have := hM_ge100 (j₁.val + 1); omega : 0 < M (j₁.val + 1)) (a := n)
        linarith
      have h3 : (n / M (j₁.val + 1) + 1) * M (j₁.val + 1) ≤ c₁ * M (j₁.val + 1) :=
        Nat.mul_le_mul_right _ hm₁.2.2.1
      omega
    have hc₂_lt : n / c₂ < M (j₂.val + 1) := by
      by_contra hge
      rw [not_lt] at hge
      have h1 : c₂ * M (j₂.val + 1) ≤ n := le_trans (Nat.mul_le_mul_left c₂ hge) (Nat.mul_div_le n c₂)
      have h2 : n < (n / M (j₂.val + 1) + 1) * M (j₂.val + 1) := by
        have := Nat.lt_div_mul_add (by have := hM_ge100 (j₂.val + 1); omega : 0 < M (j₂.val + 1)) (a := n)
        linarith
      have h3 : (n / M (j₂.val + 1) + 1) * M (j₂.val + 1) ≤ c₂ * M (j₂.val + 1) :=
        Nat.mul_le_mul_right _ hm₂.2.2.1
      omega
    have hs₁_lt : s₁ < M (j₁.val + 1) := by
      have hc₁_pos : 0 < c₁ := by have := (Finset.mem_Icc.mp hm₁.1).1; omega
      have hs_le : s₁ ≤ n / c₁ := (Nat.le_div_iff_mul_le hc₁_pos).mpr (by linarith)
      exact lt_of_le_of_lt hs_le hc₁_lt
    have hs₂_lt : s₂ < M (j₂.val + 1) := by
      have hc₂_pos : 0 < c₂ := by have := (Finset.mem_Icc.mp hm₂.1).1; omega
      have hs_le : s₂ ≤ n / c₂ := (Nat.le_div_iff_mul_le hc₂_pos).mpr (by linarith)
      exact lt_of_le_of_lt hs_le hc₂_lt
    have hsm₁ : IsSmooth (M (j₁.val + 1)) s₁ := isSmooth_of_lt hs₁_pos hs₁_lt
    have hsm₂ : IsSmooth (M (j₂.val + 1)) s₂ := isSmooth_of_lt hs₂_pos hs₂_lt
    rcases lt_trichotomy j₁.val j₂.val with hlt | heq | hgt
    · have hM_le : M (j₁.val + 1) ≤ M (j₂.val + 1) := hM_mono (by omega : j₁.val + 1 ≤ j₂.val + 1)
      have hs₁_sm2 : IsSmooth (M (j₂.val + 1)) s₁ := fun p hp hpd => le_trans (hsm₁ p hp hpd) hM_le
      have hc₁_pos : c₁ ≠ 0 := by have := (Finset.mem_Icc.mp hm₁.1).1; omega
      have hr_x : roughPart (M (j₂.val + 1)) x = c₂ := by
        have h := (smoothPart_roughPart_unique hx0 hsm₂ hm₂.2.1 (by rw [mul_comm, hs₂_eq])).2
        exact h.symm
      have hr_c₁ : roughPart (M (j₂.val + 1)) c₁ = c₂ := by
        calc roughPart (M (j₂.val + 1)) c₁
            = roughPart (M (j₂.val + 1)) (s₁ * c₁) := (roughPart_mul_of_smooth (by omega) hs₁_sm2 hc₁_pos).symm
          _ = roughPart (M (j₂.val + 1)) x := by rw [mul_comm, ← hs₁_eq]
          _ = c₂ := hr_x
      have hbad := hm₁.2.2.2.2 j₂ hlt
      rw [hr_c₁] at hbad
      omega
    · have hj_eq : j₁ = j₂ := Fin.ext heq
      subst hj_eq
      have h1 := (smoothPart_roughPart_unique hx0 hsm₁ hm₁.2.1 (by rw [mul_comm, hs₁_eq])).2
      have h2 := (smoothPart_roughPart_unique hx0 hsm₂ hm₂.2.1 (by rw [mul_comm, hs₂_eq])).2
      exact h1.trans h2.symm
    · have hM_le : M (j₂.val + 1) ≤ M (j₁.val + 1) := hM_mono (by omega : j₂.val + 1 ≤ j₁.val + 1)
      have hs₂_sm1 : IsSmooth (M (j₁.val + 1)) s₂ := fun p hp hpd => le_trans (hsm₂ p hp hpd) hM_le
      have hc₂_pos : c₂ ≠ 0 := by have := (Finset.mem_Icc.mp hm₂.1).1; omega
      have hr_x : roughPart (M (j₁.val + 1)) x = c₁ := by
        have h := (smoothPart_roughPart_unique hx0 hsm₁ hm₁.2.1 (by rw [mul_comm, hs₁_eq])).2
        exact h.symm
      have hr_c₂ : roughPart (M (j₁.val + 1)) c₂ = c₁ := by
        calc roughPart (M (j₁.val + 1)) c₂
            = roughPart (M (j₁.val + 1)) (s₂ * c₂) := (roughPart_mul_of_smooth (by omega) hs₂_sm1 hc₂_pos).symm
          _ = roughPart (M (j₁.val + 1)) x := by rw [mul_comm, ← hs₂_eq]
          _ = c₁ := hr_x
      have hbad := hm₂.2.2.2.2 j₁ hgt
      rw [hr_c₂] at hbad
      omega
  · -- Uncovered bound: ≤ η * n
    let Uncov := Finset.Icc 2 n \ C.biUnion (cone n)
    let E0 := (Finset.Icc 1 n).filter (fun y => n / K < roughPart M₀ y)
    let Esmall := (Finset.Icc 1 n).filter (fun (y : ℕ) => (y : ℝ) < η' * (n : ℝ))
    let Esmooth : Fin L → Finset ℕ := fun j =>
      (Finset.Icc 1 n).filter (fun y =>
        ((2 ^ (s - 1) : ℕ) : ℝ) * Real.log (Nat.cast (M j.val)) ≤ Real.log (Nat.cast (smoothPart (M j.val) y)))
    let Ecrt := (Finset.Icc 1 n).filter (fun y => ∀ j : Fin L, ¬ Nat.Coprime y (Q j))
    have hUncov_sub : Uncov ⊆ E0 ∪ Esmall ∪ (Finset.univ.biUnion Esmooth) ∪ Ecrt := by
      intro y hy
      have hyIcc := (Finset.mem_sdiff.mp hy).1
      have hynotcov := (Finset.mem_sdiff.mp hy).2
      have hy2 := (Finset.mem_Icc.mp hyIcc).1
      have hyn := (Finset.mem_Icc.mp hyIcc).2
      have hy1n : y ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, hyn⟩
      by_cases hy0 : y ∈ E0
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hy0))
      by_cases hysm : y ∈ Esmall
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hysm))
      by_cases hycrt : y ∈ Ecrt
      · exact Finset.mem_union_right _ hycrt
      -- Otherwise y ∉ E0, y ∉ Esmall, y ∉ Ecrt
      have hr0_le : roughPart M₀ y ≤ n / K := by
        simp only [E0, Finset.mem_filter, hy1n, true_and, not_lt] at hy0
        exact hy0
      have hy_ge : η' * (n : ℝ) ≤ (y : ℝ) := by
        simp only [Esmall, Finset.mem_filter, hy1n, true_and, not_lt] at hysm
        exact hysm
      have hex_j : ∃ j : Fin L, Nat.Coprime y (Q j) := by
        simp only [Ecrt, Finset.mem_filter, hy1n, true_and] at hycrt
        push Not at hycrt
        exact hycrt
      obtain ⟨j₀, hj₀⟩ := hex_j
      by_cases hlow : roughPart (M (j₀.val + 1)) y ≤ n / M (j₀.val + 1)
      · -- Then y ∈ Esmooth j₀
        have hr_eq : roughPart (M j₀.val) y = roughPart (M (j₀.val + 1)) y := by
          have hdiv_eq : smoothPart (M j₀.val) y * roughPart (M j₀.val) y = y :=
            smoothPart_mul_roughPart (by omega)
          have hsm_next : IsSmooth (M (j₀.val + 1)) (smoothPart (M j₀.val) y) := fun p hp hpd =>
            le_trans (isSmooth_smoothPart _ _ p hp hpd) (hM_lt j₀.val).le
          have hr_rough : IsRough (M (j₀.val + 1)) (roughPart (M j₀.val) y) := by
            intro p hp hpd
            by_contra hle
            rw [not_lt] at hle
            have hp_gt : M j₀.val < p := isRough_roughPart (M j₀.val) y p hp hpd
            have hp_mem : p ∈ (Finset.Ioc (M j₀.val) (M (j₀.val + 1))).filter Nat.Prime :=
              Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp_gt, hle⟩, hp⟩
            have hpQ : p ∣ Q j₀ := Finset.dvd_prod_of_mem _ hp_mem
            have hpy : p ∣ y := dvd_trans hpd (roughPart_dvd _ (by omega))
            have h1 : p ∣ Nat.gcd y (Q j₀) := Nat.dvd_gcd hpy hpQ
            rw [hj₀.gcd_eq_one] at h1
            exact hp.not_dvd_one h1
          exact (smoothPart_roughPart_unique (by omega : y ≠ 0) hsm_next hr_rough hdiv_eq).2
        have hr_le : roughPart (M j₀.val) y ≤ n / M (j₀.val + 1) := hr_eq ▸ hlow
        have hM_next_pos : (0 : ℝ) < (M (j₀.val + 1) : ℝ) := by
          exact_mod_cast (by have := hM_ge100 (j₀.val + 1); omega : 0 < M (j₀.val + 1))
        have hdiv_le : ((n / M (j₀.val + 1) : ℕ) : ℝ) ≤ (n : ℝ) / (M (j₀.val + 1) : ℝ) := by
          rw [le_div_iff₀ hM_next_pos]
          exact_mod_cast Nat.div_mul_le_self n (M (j₀.val + 1))
        have hprod_y : (smoothPart (M j₀.val) y : ℝ) * (roughPart (M j₀.val) y : ℝ) = (y : ℝ) := by
          exact_mod_cast smoothPart_mul_roughPart (by omega : y ≠ 0)
        have hsm_ge : η' * (M (j₀.val + 1) : ℝ) ≤ (smoothPart (M j₀.val) y : ℝ) := by
          have h1 : η' * (n : ℝ) ≤ (smoothPart (M j₀.val) y : ℝ) * ((n / M (j₀.val + 1) : ℕ) : ℝ) := by
            calc η' * (n : ℝ) ≤ (y : ℝ) := hy_ge
              _ = (smoothPart (M j₀.val) y : ℝ) * (roughPart (M j₀.val) y : ℝ) := hprod_y.symm
              _ ≤ (smoothPart (M j₀.val) y : ℝ) * ((n / M (j₀.val + 1) : ℕ) : ℝ) :=
                  mul_le_mul_of_nonneg_left (by exact_mod_cast hr_le) (Nat.cast_nonneg _)
          have h2 : η' * (n : ℝ) ≤ (smoothPart (M j₀.val) y : ℝ) * ((n : ℝ) / (M (j₀.val + 1) : ℝ)) :=
            le_trans h1 (mul_le_mul_of_nonneg_left hdiv_le (Nat.cast_nonneg _))
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          rw [mul_div_assoc', le_div_iff₀ hM_next_pos] at h2
          have h3 : (η' * (M (j₀.val + 1) : ℝ)) * (n : ℝ) ≤ (smoothPart (M j₀.val) y : ℝ) * (n : ℝ) := by
            linarith
          exact le_of_mul_le_mul_right h3 hn_pos
        have hMj_pos : (0 : ℝ) < (Nat.cast (M j₀.val) : ℝ) := by
          exact_mod_cast (by have := hM_ge100 j₀.val; omega : 0 < M j₀.val)
        have h2s_add : 2 ^ s = 2 ^ (s - 1) + 2 ^ (s - 1) := by
          have hs_eq : s = (s - 1) + 1 := by omega
          conv_lhs => rw [hs_eq, pow_succ, mul_two]
        have hM_split : (M (j₀.val + 1) : ℝ) = (Nat.cast (M j₀.val) : ℝ) ^ (2 ^ (s - 1)) * (Nat.cast (M j₀.val) : ℝ) ^ (2 ^ (s - 1)) := by
          have hnat : M (j₀.val + 1) = (M j₀.val) ^ (2 ^ (s - 1)) * (M j₀.val) ^ (2 ^ (s - 1)) := by
            change (M j₀.val) ^ (2 ^ s) = _
            rw [h2s_add, pow_add]
          exact_mod_cast hnat
        have h_eta_M : 1 ≤ η' * (Nat.cast (M j₀.val) : ℝ) ^ (2 ^ (s - 1)) := by
          have hM0_Mj : (M₀ : ℝ) ≤ (Nat.cast (M j₀.val) : ℝ) := by exact_mod_cast hM_mono (Nat.zero_le _)
          have hM_le_pow : (Nat.cast (M j₀.val) : ℝ) ≤ (Nat.cast (M j₀.val) : ℝ) ^ (2 ^ (s - 1)) := by
            have : (1 : ℝ) ≤ (Nat.cast (M j₀.val) : ℝ) := by exact_mod_cast (by have := hM_ge100 j₀.val; omega : 1 ≤ M j₀.val)
            exact le_self_pow₀ this (Nat.ne_zero_of_lt Nat.one_le_two_pow)
          exact le_trans hM₀_eta (mul_le_mul_of_nonneg_left (le_trans hM0_Mj hM_le_pow) hη'.le)
        have hpow_le_sm : ((Nat.cast (M j₀.val) : ℝ) ^ (2 ^ (s - 1))) ≤ (smoothPart (M j₀.val) y : ℝ) := by
          calc (Nat.cast (M j₀.val) : ℝ) ^ (2 ^ (s - 1))
              ≤ (η' * (Nat.cast (M j₀.val) : ℝ) ^ (2 ^ (s - 1))) * (Nat.cast (M j₀.val) : ℝ) ^ (2 ^ (s - 1)) := by
                nlinarith [pow_nonneg hMj_pos.le (2 ^ (s - 1))]
            _ = η' * (M (j₀.val + 1) : ℝ) := by rw [hM_split]; ring
            _ ≤ (smoothPart (M j₀.val) y : ℝ) := hsm_ge
        have hlog_sm : ((2 ^ (s - 1) : ℕ) : ℝ) * Real.log (Nat.cast (M j₀.val) : ℝ) ≤
            Real.log (smoothPart (M j₀.val) y : ℝ) := by
          have h1 := Real.log_le_log (pow_pos hMj_pos _) hpow_le_sm
          rw [Real.log_pow] at h1
          exact h1
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨hy1n, hlog_sm⟩⟩))
      · -- Otherwise n / M (j₀ + 1) < roughPart (M (j₀ + 1)) y; take max i_max
        let Idx := (Finset.univ : Finset (Fin L)).filter
          (fun i => n / M (i.val + 1) < roughPart (M (i.val + 1)) y)
        have hIdx_ne : Idx.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hlow⟩⟩
        let imax := Idx.max' hIdx_ne
        have himax_mem := Finset.mem_filter.mp (Finset.max'_mem Idx hIdx_ne)
        let a := roughPart (M (imax.val + 1)) y
        have ha_gt : n / M (imax.val + 1) < a := himax_mem.2
        have ha_ge2 : 2 ≤ a := by
          have hM_le_L : M (imax.val + 1) ≤ M L := hM_mono imax.isLt
          have hdiv2 : 2 ≤ n / M (imax.val + 1) :=
            Nat.le_div_iff_mul_le (by have := hM_ge100 (imax.val + 1); omega) |>.mpr
              (by nlinarith)
          omega
        have ha_len : a ≤ n := le_trans (roughPart_le _ (by omega)) hyn
        have hM₀_le : M₀ ≤ M (imax.val + 1) := by
          simpa [M] using hM_mono (Nat.zero_le (imax.val + 1))
        have ha_leK : a ≤ n / K := le_trans (roughPart_le_of_le hM₀_le (by omega)) hr0_le
        have ha_max : ∀ i : Fin L, imax.val < i.val → roughPart (M (i.val + 1)) a ≤ n / M (i.val + 1) := by
          intro i hi
          have hi_not : i ∉ Idx := fun him =>
            Nat.not_lt.mpr (Finset.le_max' Idx i him) hi
          simp only [Idx, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi_not
          have hM_le : M (imax.val + 1) ≤ M (i.val + 1) := hM_mono (Nat.add_le_add_right hi.le 1)
          have hr_eq_a : roughPart (M (i.val + 1)) a = roughPart (M (i.val + 1)) y := by
            have ha0 : a ≠ 0 := by omega
            have hsm : IsSmooth (M (i.val + 1)) (smoothPart (M (imax.val + 1)) y) := fun p hp hpd =>
              le_trans (isSmooth_smoothPart _ _ p hp hpd) hM_le
            calc roughPart (M (i.val + 1)) a
                = roughPart (M (i.val + 1)) (smoothPart (M (imax.val + 1)) y * a) :=
                  (roughPart_mul_of_smooth (smoothPart_pos _ _).ne' hsm ha0).symm
              _ = roughPart (M (i.val + 1)) y := by
                  rw [smoothPart_mul_roughPart (by omega : y ≠ 0)]
          rw [hr_eq_a]
          exact hi_not
        have haC : a ∈ C := Finset.mem_biUnion.mpr ⟨imax, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha_ge2, ha_len⟩,
            isRough_roughPart _ _, ha_gt, ha_leK, ha_max⟩⟩
        have hy_cone : y ∈ C.biUnion (cone n) := Finset.mem_biUnion.mpr ⟨a, haC,
          (mem_cone_iff ha_ge2).mpr ⟨hyIcc, roughPart_dvd _ (by omega)⟩⟩
        exact (hynotcov hy_cone).elim
    -- Bound E0
    have hE0_bound : (E0.card : ℝ) ≤ η' * (n : ℝ) + (K : ℝ) * (primorial M₀ : ℝ) := by
      have hsm_lt_K : ∀ y ∈ E0, smoothPart M₀ y ∈ Finset.Icc 1 (K - 1) := by
        intro y hy
        have hy1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).1
        have hyn := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).2
        have hr_gt := (Finset.mem_filter.mp hy).2
        refine Finset.mem_Icc.mpr ⟨smoothPart_pos M₀ y, ?_⟩
        by_contra hnot
        have hK_le : K ≤ smoothPart M₀ y := by omega
        have hmul_le : K * (n / K + 1) ≤ smoothPart M₀ y * roughPart M₀ y :=
          Nat.mul_le_mul hK_le hr_gt
        rw [smoothPart_mul_roughPart (by omega)] at hmul_le
        have hlt_n : n < K * (n / K + 1) := by
          have := Nat.lt_div_mul_add (by omega : 0 < K) (a := n)
          linarith
        omega
      have hfib_le : ∀ s₀ ∈ Finset.Icc 1 (K - 1),
          ((E0.filter (fun y => smoothPart M₀ y = s₀)).card : ℝ) ≤
          (n : ℝ) * (∏ p ∈ primesUpTo M₀, (1 - 1 / (p : ℝ))) + (primorial M₀ : ℝ) := by
        intro s₀ hs₀_Icc
        have hs₀_pos : 0 < s₀ := (Finset.mem_Icc.mp hs₀_Icc).1
        let F_s := E0.filter (fun y => smoothPart M₀ y = s₀)
        let G_s := (Finset.Icc 1 (n / s₀)).filter (fun r => Nat.Coprime r (primorial M₀))
        have hinj : Set.InjOn (fun y => roughPart M₀ y) F_s := by
          intro y₁ hy₁ y₂ hy₂ heq
          have hy₁E := (Finset.mem_filter.mp hy₁).1
          have hy₂E := (Finset.mem_filter.mp hy₂).1
          have hy₁0 : y₁ ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy₁E).1).1; omega
          have hy₂0 : y₂ ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy₂E).1).1; omega
          have hs₁ : smoothPart M₀ y₁ = s₀ := (Finset.mem_filter.mp hy₁).2
          have hs₂ : smoothPart M₀ y₂ = s₀ := (Finset.mem_filter.mp hy₂).2
          dsimp only at heq
          calc y₁ = smoothPart M₀ y₁ * roughPart M₀ y₁ := (smoothPart_mul_roughPart hy₁0).symm
            _ = s₀ * roughPart M₀ y₂ := by rw [hs₁, heq]
            _ = smoothPart M₀ y₂ * roughPart M₀ y₂ := by rw [hs₂]
            _ = y₂ := smoothPart_mul_roughPart hy₂0
        have hsub_G : F_s.image (fun y => roughPart M₀ y) ⊆ G_s := by
          intro r hr
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hr
          have hyE := (Finset.mem_filter.mp hy).1
          have hy1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hyE).1).1
          have hyn := (Finset.mem_Icc.mp (Finset.mem_filter.mp hyE).1).2
          have hs_eq : smoothPart M₀ y = s₀ := (Finset.mem_filter.mp hy).2
          have hr_pos : 0 < roughPart M₀ y := roughPart_pos M₀ y
          have hmul : s₀ * roughPart M₀ y ≤ n := by
            rw [← hs_eq, smoothPart_mul_roughPart (by omega)]
            exact hyn
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr_pos,
            (Nat.le_div_iff_mul_le hs₀_pos).mpr (by linarith)⟩, ?_⟩
          exact (isRough_iff_coprime_primorial hr_pos.ne').mp (isRough_roughPart M₀ y)
        have hcard_Fs : F_s.card ≤ G_s.card := by
          rw [← Finset.card_image_of_injOn hinj]
          exact Finset.card_le_card hsub_G
        have hG_le := card_Icc_coprime_le (N := n / s₀) (Q := primorial M₀) (primorial_pos M₀)
        have htot_eq : ((primorial M₀).totient : ℝ) / (primorial M₀ : ℝ) =
            ∏ p ∈ primesUpTo M₀, (1 - 1 / (p : ℝ)) :=
          totient_div_eq_prod_of_primes (primesUpTo M₀) (fun p hp => (Finset.mem_filter.mp hp).2)
        have hdiv_le : ((n / s₀ : ℕ) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast Nat.div_le_self n s₀
        have hprod_nn : 0 ≤ ∏ p ∈ primesUpTo M₀, (1 - 1 / (p : ℝ)) :=
          Finset.prod_nonneg fun p hp => by
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
            linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp2]
        calc (F_s.card : ℝ) ≤ (G_s.card : ℝ) := by exact_mod_cast hcard_Fs
          _ ≤ ((n / s₀ : ℕ) : ℝ) * ((primorial M₀).totient : ℝ) / (primorial M₀ : ℝ) +
                (primorial M₀ : ℝ) := hG_le
          _ = ((n / s₀ : ℕ) : ℝ) * (∏ p ∈ primesUpTo M₀, (1 - 1 / (p : ℝ))) +
                (primorial M₀ : ℝ) := by rw [← htot_eq, mul_div_assoc]
          _ ≤ (n : ℝ) * (∏ p ∈ primesUpTo M₀, (1 - 1 / (p : ℝ))) + (primorial M₀ : ℝ) := by
              linarith [mul_le_mul_of_nonneg_right hdiv_le hprod_nn]
      have hcard_eq : E0.card = ∑ s₀ ∈ Finset.Icc 1 (K - 1), (E0.filter (fun y => smoothPart M₀ y = s₀)).card :=
        Finset.card_eq_sum_card_fiberwise hsm_lt_K
      calc (E0.card : ℝ)
          = ∑ s₀ ∈ Finset.Icc 1 (K - 1), ((E0.filter (fun y => smoothPart M₀ y = s₀)).card : ℝ) := by
            rw [hcard_eq]; push_cast; rfl
        _ ≤ ∑ _ ∈ Finset.Icc 1 (K - 1),
              ((n : ℝ) * (∏ p ∈ primesUpTo M₀, (1 - 1 / (p : ℝ))) + (primorial M₀ : ℝ)) :=
            Finset.sum_le_sum hfib_le
        _ = ((K - 1 : ℕ) : ℝ) * ((n : ℝ) * (∏ p ∈ primesUpTo M₀, (1 - 1 / (p : ℝ))) + (primorial M₀ : ℝ)) := by
            simp; ring
        _ ≤ (K : ℝ) * ((n : ℝ) * (∏ p ∈ primesUpTo M₀, (1 - 1 / (p : ℝ))) + (primorial M₀ : ℝ)) := by
            refine mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le K 1) ?_
            refine add_nonneg (mul_nonneg (Nat.cast_nonneg _) ?_) (Nat.cast_nonneg _)
            exact Finset.prod_nonneg fun p hp => by
              have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
              linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp2]
        _ = (n : ℝ) * ((K : ℝ) * (∏ p ∈ primesUpTo M₀, (1 - 1 / (p : ℝ)))) +
              (K : ℝ) * (primorial M₀ : ℝ) := by ring
        _ ≤ (n : ℝ) * η' + (K : ℝ) * (primorial M₀ : ℝ) := by
            exact add_le_add (mul_le_mul_of_nonneg_left hM₀_prod (Nat.cast_nonneg _)) le_rfl
        _ = η' * (n : ℝ) + (K : ℝ) * (primorial M₀ : ℝ) := by ring
    -- Bound Esmall
    have hEsmall_bound : (Esmall.card : ℝ) ≤ η' * (n : ℝ) := by
      let m := Nat.floor (η' * (n : ℝ))
      have hsub_sm : Esmall ⊆ Finset.Icc 1 m := by
        intro y hy
        have hy1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1).1
        have hylt := (Finset.mem_filter.mp hy).2
        exact Finset.mem_Icc.mpr ⟨hy1, Nat.le_floor hylt.le⟩
      have hcard_le : Esmall.card ≤ m := (Finset.card_le_card hsub_sm).trans_eq (by simp)
      exact le_trans (by exact_mod_cast hcard_le) (Nat.floor_le (by positivity))
    -- Bound biUnion Esmooth
    have hEsmooth_bound : ((Finset.univ.biUnion Esmooth).card : ℝ) ≤ η' * (n : ℝ) := by
      have h1 : ((Finset.univ.biUnion Esmooth).card : ℝ) ≤ ∑ j : Fin L, (Esmooth j).card := by
        exact_mod_cast Finset.card_biUnion_le
      have h2 : ∀ j : Fin L, ((Esmooth j).card : ℝ) ≤
          (n : ℝ) * momentConst 13 / ((2 ^ (s - 1) : ℕ) : ℝ) ^ 13 := by
        intro j
        exact card_Icc_smoothPart_ge_pow_le (M j.val) n 13 (by have := hM_ge100 j.val; omega)
          (by have := hM_ge100 L; omega) (by norm_num) (by positivity)
      calc ((Finset.univ.biUnion Esmooth).card : ℝ)
          ≤ ∑ j : Fin L, ((Esmooth j).card : ℝ) := by push_cast at h1; exact h1
        _ ≤ ∑ _ : Fin L, (n : ℝ) * momentConst 13 / ((2 ^ (s - 1) : ℕ) : ℝ) ^ 13 :=
            Finset.sum_le_sum fun j _ => h2 j
        _ = (n : ℝ) * ((L : ℝ) * momentConst 13 / ((2 ^ (s - 1) : ℕ) : ℝ) ^ 13) := by
            simp [Finset.sum_const]; ring
        _ ≤ (n : ℝ) * η' := mul_le_mul_of_nonneg_left hL_mom (Nat.cast_nonneg _)
        _ = η' * (n : ℝ) := by ring
    -- Bound Ecrt
    have hEcrt_bound : (Ecrt.card : ℝ) ≤ η' * (n : ℝ) + ((∏ j : Fin L, Q j : ℕ) : ℝ) := by
      have h1 := card_Icc_forall_not_coprime_le (N := n) Q hQ_pos hQ_cop
      calc (Ecrt.card : ℝ)
          ≤ (n : ℝ) * (∏ j : Fin L, (1 - ((Q j).totient : ℝ) / (Q j : ℝ))) +
              ((∏ j : Fin L, Q j : ℕ) : ℝ) := h1
        _ ≤ (n : ℝ) * η' + ((∏ j : Fin L, Q j : ℕ) : ℝ) :=
            add_le_add (mul_le_mul_of_nonneg_left hQ_prod_le (Nat.cast_nonneg _)) le_rfl
        _ = η' * (n : ℝ) + ((∏ j : Fin L, Q j : ℕ) : ℝ) := by ring
    -- Combine all 4 error bounds
    have hcard_u1 : (Uncov.card : ℝ) ≤
        (E0.card : ℝ) + (Esmall.card : ℝ) + ((Finset.univ.biUnion Esmooth).card : ℝ) + (Ecrt.card : ℝ) := by
      have hnat : Uncov.card ≤ E0.card + Esmall.card + (Finset.univ.biUnion Esmooth).card + Ecrt.card := by
        have h0 := Finset.card_le_card hUncov_sub
        have h1 := Finset.card_union_le (E0 ∪ Esmall ∪ Finset.univ.biUnion Esmooth) Ecrt
        have h2 := Finset.card_union_le (E0 ∪ Esmall) (Finset.univ.biUnion Esmooth)
        have h3 := Finset.card_union_le E0 Esmall
        omega
      exact_mod_cast hnat
    have hcard_u2 : ((Finset.Icc 2 n \ C.biUnion (cone n)).card : ℝ) ≤ η * (n : ℝ) := by
      change (Uncov.card : ℝ) ≤ η * (n : ℝ)
      have h5 : η = 5 * η' := by dsimp [η']; ring
      rw [h5]
      linarith
    linarith

lemma exists_blockTree (r : ℕ) (hr : 1 ≤ r) (δ : ℝ) (hδ : 0 < δ) (Kbot : ℕ) (hKbot : 2 ≤ Kbot) :
    ∃ (Kmin Mmax : Fin r → ℕ) (N₀ : ℕ),
      1 ≤ N₀ ∧
      (∀ ℓ, 0 < Kmin ℓ) ∧
      Kbot ≤ Kmin ⟨r - 1, by omega⟩ ∧
      (∀ ℓ : Fin r, ∑ j ∈ Finset.univ.filter (· < ℓ), (Mmax ℓ : ℝ) / (Kmin j : ℝ) ≤ (ℓ.val : ℝ) * δ) ∧
      ∀ n ≥ N₀, ∃ T : BlockTree n r,
        T.Kmin = Kmin ∧ T.Mmax = Mmax ∧
        ((Finset.Icc 2 n \ (T.C ⟨r - 1, by omega⟩).biUnion (cone n)).card : ℝ) ≤
          (r : ℝ) * δ * (n : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  induction m generalizing Kbot with
  | zero =>
    obtain ⟨Mmax₀, N₀, _, hN₀, hlevel⟩ := exists_level1_blocks δ hδ Kbot hKbot
    refine ⟨fun _ => Kbot, fun _ => Mmax₀, N₀, hN₀, fun _ => by dsimp; omega, le_rfl, ?_, ?_⟩
    · intro ℓ
      have hfilt : Finset.univ.filter (· < ℓ) = ∅ := by
        ext j
        simp [Fin.eq_zero]
      rw [hfilt, Finset.sum_empty]
      positivity
    · intro n hn
      obtain ⟨C₀, hC₀_sub, hC₀_bnds, hC₀_disj, hC₀_uncov⟩ := hlevel n hn
      refine ⟨{
        hr := by omega
        C := fun _ => C₀
        Kmin := fun _ => Kbot
        Mmax := fun _ => Mmax₀
        subset_Icc := fun _ => hC₀_sub
        Kmin_pos := fun _ => by omega
        cone_bounds := fun _ => hC₀_bnds
        disj := fun _ => hC₀_disj
        nested := fun ℓ h => by omega
      }, rfl, rfl, ?_⟩
      simpa using hC₀_uncov
  | succ m ih =>
    obtain ⟨Kmin_sub, Mmax_sub, N_sub, hN_sub, hKmin_pos, hKbot_sub, hsum_sub, htree_sub⟩ :=
      ih Kbot hKbot (by omega)
    let M_sup : ℕ := Finset.univ.sup' Finset.univ_nonempty Mmax_sub
    let K_top : ℕ := max 2 (max N_sub (max (Nat.ceil (2 / δ) + 2) (Nat.ceil ((M_sup : ℝ) / δ) + 1)))
    have hK_top_ge2 : 2 ≤ K_top := le_max_left _ _
    have hK_top_Nsub : N_sub ≤ K_top := le_trans (le_max_left _ _) (le_max_right _ _)
    have hK_top_2delta : (2 / δ) ≤ (K_top : ℝ) := by
      have hceil := Nat.le_ceil (2 / δ)
      have hle : Nat.ceil (2 / δ) ≤ K_top :=
        le_trans (by omega : Nat.ceil (2 / δ) ≤ Nat.ceil (2 / δ) + 2)
          (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      exact le_trans hceil (by exact_mod_cast hle)
    have hK_top_Msup : ∀ j : Fin (m + 1), (Mmax_sub j : ℝ) / (K_top : ℝ) ≤ δ := by
      intro j
      have hj_le : (Mmax_sub j : ℝ) ≤ (M_sup : ℝ) := by
        exact_mod_cast Finset.le_sup' Mmax_sub (Finset.mem_univ j)
      have hceil := Nat.le_ceil ((M_sup : ℝ) / δ)
      have hle : Nat.ceil ((M_sup : ℝ) / δ) ≤ K_top :=
        le_trans (by omega : Nat.ceil ((M_sup : ℝ) / δ) ≤ Nat.ceil ((M_sup : ℝ) / δ) + 1)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      have hK_ge : (M_sup : ℝ) / δ ≤ (K_top : ℝ) := le_trans hceil (by exact_mod_cast hle)
      have hK_pos : (0 : ℝ) < (K_top : ℝ) := by exact_mod_cast (by omega : 0 < K_top)
      rw [div_le_iff₀ hK_pos]
      rw [div_le_iff₀ hδ] at hK_ge
      linarith
    obtain ⟨Mmax_top, N_top, _, hN_top, hlevel_top⟩ :=
      exists_level1_blocks (δ / 2) (by linarith) K_top hK_top_ge2
    let Kmin : Fin (m + 2) → ℕ := Fin.cons K_top Kmin_sub
    let Mmax : Fin (m + 2) → ℕ := Fin.cons Mmax_top Mmax_sub
    refine ⟨Kmin, Mmax, N_top, hN_top, ?_, ?_, ?_, ?_⟩
    · intro ℓ
      refine Fin.cases ?_ ?_ ℓ
      · simp only [Kmin, Fin.cons_zero]; omega
      · intro j; exact hKmin_pos j
    · have hlast : (⟨m + 2 - 1, by omega⟩ : Fin (m + 2)) = (⟨m, by omega⟩ : Fin (m + 1)).succ := by
        ext; simp
      rw [hlast]
      dsimp only [Kmin]
      rw [Fin.cons_succ]
      exact hKbot_sub
    · intro ℓ
      refine Fin.cases ?_ ?_ ℓ
      · have hfilt : Finset.univ.filter (· < (0 : Fin (m + 2))) = ∅ := by
          ext j; simp
        rw [hfilt, Finset.sum_empty]
        positivity
      · intro j
        have hfilt_eq : Finset.univ.filter (· < j.succ) =
            insert 0 ((Finset.univ.filter (· < j)).image Fin.succ) := by
          ext i
          refine Fin.cases ?_ ?_ i
          · simp [Fin.succ_pos]
          · intro k
            simp [Fin.succ_lt_succ_iff]
        have h0_not : (0 : Fin (m + 2)) ∉ (Finset.univ.filter (· < j)).image Fin.succ := by
          intro h
          obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h
          exact Fin.succ_ne_zero k hk
        rw [hfilt_eq, Finset.sum_insert h0_not,
          Finset.sum_image (fun a _ b _ hab => Fin.succ_injective _ hab)]
        have hsum_j := hsum_sub j
        have h0_le : (Mmax j.succ : ℝ) / (Kmin 0 : ℝ) ≤ δ := by
          simpa [Kmin, Mmax] using hK_top_Msup j
        have hsucc_eq : ∀ i : Fin (m + 1),
            (Mmax j.succ : ℝ) / (Kmin i.succ : ℝ) = (Mmax_sub j : ℝ) / (Kmin_sub i : ℝ) := by
          intro i; simp [Kmin, Mmax]
        simp_rw [hsucc_eq]
        have hval : ((j.succ : Fin (m + 2)).val : ℝ) = (j.val : ℝ) + 1 := by
          simp
        rw [hval]
        linarith
    · intro n hn
      obtain ⟨C_top, hCtop_sub, hCtop_bnds, hCtop_disj, hCtop_uncov⟩ := hlevel_top n hn
      have hsub_exists : ∀ a ∈ C_top, ∃ T_a : BlockTree (n / a) (m + 1),
          T_a.Kmin = Kmin_sub ∧ T_a.Mmax = Mmax_sub ∧
          ((Finset.Icc 2 (n / a) \ (T_a.C ⟨m, by omega⟩).biUnion (cone (n / a))).card : ℝ) ≤
            ((m + 1 : ℕ) : ℝ) * δ * ((n / a : ℕ) : ℝ) := by
        intro a ha
        have ha_K : K_top ≤ n / a := (hCtop_bnds a ha).1
        exact htree_sub (n / a) (le_trans hK_top_Nsub ha_K)
      let Tsub : ∀ a, a ∈ C_top → BlockTree (n / a) (m + 1) :=
        fun a ha => Classical.choose (hsub_exists a ha)
      have hTsub_spec : ∀ a (ha : a ∈ C_top),
          (Tsub a ha).Kmin = Kmin_sub ∧ (Tsub a ha).Mmax = Mmax_sub ∧
          ((Finset.Icc 2 (n / a) \ ((Tsub a ha).C ⟨m, by omega⟩).biUnion (cone (n / a))).card : ℝ) ≤
            ((m + 1 : ℕ) : ℝ) * δ * ((n / a : ℕ) : ℝ) :=
        fun a ha => Classical.choose_spec (hsub_exists a ha)
      let C : Fin (m + 2) → Finset ℕ := Fin.cons C_top fun j =>
        C_top.attach.biUnion fun a => ((Tsub a.1 a.2).C j).image (a.1 * ·)
      have hC_sub : ∀ ℓ, C ℓ ⊆ Finset.Icc 2 n := by
        intro ℓ
        refine Fin.cases ?_ ?_ ℓ
        · exact hCtop_sub
        · intro j c hc
          simp only [C, Fin.cons_succ, Finset.mem_biUnion, Finset.mem_attach, true_and,
            Finset.mem_image] at hc
          obtain ⟨⟨a, ha⟩, b, hb, rfl⟩ := hc
          have haIcc := Finset.mem_Icc.mp (hCtop_sub ha)
          have hbIcc := Finset.mem_Icc.mp ((Tsub a ha).subset_Icc j hb)
          exact Finset.mem_Icc.mpr ⟨by nlinarith,
            le_trans (Nat.mul_le_mul_left a hbIcc.2) (Nat.mul_div_le n a)⟩
      have hC_bnds : ∀ ℓ, ∀ c ∈ C ℓ, Kmin ℓ ≤ n / c ∧ n / c ≤ Mmax ℓ := by
        intro ℓ
        refine Fin.cases ?_ ?_ ℓ
        · intro c hc; simpa [C, Kmin, Mmax] using hCtop_bnds c hc
        · intro j c hc
          simp only [C, Fin.cons_succ, Finset.mem_biUnion, Finset.mem_attach, true_and,
            Finset.mem_image] at hc
          obtain ⟨⟨a, ha⟩, b, hb, rfl⟩ := hc
          have hdiv_eq : n / (a * b) = (n / a) / b := by
            rw [Nat.div_div_eq_div_mul, mul_comm]
          have hb_bnds := (Tsub a ha).cone_bounds j b hb
          rw [(hTsub_spec a ha).1] at hb_bnds
          rw [(hTsub_spec a ha).2.1] at hb_bnds
          simpa [Kmin, Mmax, hdiv_eq] using hb_bnds
      have hC_disj : ∀ ℓ, ∀ c₁ ∈ C ℓ, ∀ c₂ ∈ C ℓ, ∀ x ∈ Finset.Icc 2 n,
          c₁ ∣ x → c₂ ∣ x → c₁ = c₂ := by
        intro ℓ
        refine Fin.cases ?_ ?_ ℓ
        · exact hCtop_disj
        · intro j c₁ hc₁ c₂ hc₂ x hx hc₁x hc₂x
          simp only [C, Fin.cons_succ, Finset.mem_biUnion, Finset.mem_attach, true_and,
            Finset.mem_image] at hc₁ hc₂
          obtain ⟨⟨a₁, ha₁⟩, b₁, hb₁, rfl⟩ := hc₁
          obtain ⟨⟨a₂, ha₂⟩, b₂, hb₂, rfl⟩ := hc₂
          have ha₁_eq_a₂ : a₁ = a₂ := hCtop_disj a₁ ha₁ a₂ ha₂ x hx
            (dvd_trans (dvd_mul_right a₁ b₁) hc₁x)
            (dvd_trans (dvd_mul_right a₂ b₂) hc₂x)
          subst ha₁_eq_a₂
          have ha₁Icc := Finset.mem_Icc.mp (hCtop_sub ha₁)
          have hb₁Icc := Finset.mem_Icc.mp ((Tsub a₁ ha₁).subset_Icc j hb₁)
          have hx_n := (Finset.mem_Icc.mp hx).2
          have ha₁_dvd_x : a₁ ∣ x := dvd_trans (dvd_mul_right a₁ b₁) hc₁x
          obtain ⟨y, hy_eq⟩ := ha₁_dvd_x
          have hyIcc : y ∈ Finset.Icc 2 (n / a₁) := by
            have hb₁y : b₁ ∣ y := by
              obtain ⟨k, hk⟩ := hc₁x
              refine ⟨k, ?_⟩
              have : a₁ * y = a₁ * (b₁ * k) := by rw [← hy_eq, hk]; ring
              exact Nat.mul_left_cancel (by omega) this
            have hb₁_pos : 2 ≤ b₁ := hb₁Icc.1
            have hy_pos : 0 < y := by
              by_contra hy0
              have : y = 0 := by omega
              subst this
              have := (Finset.mem_Icc.mp hx).1
              omega
            exact Finset.mem_Icc.mpr ⟨le_trans hb₁_pos (Nat.le_of_dvd hy_pos hb₁y),
              (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)⟩
          have hb₁_dvd_y : b₁ ∣ y := by
            obtain ⟨k, hk⟩ := hc₁x
            exact ⟨k, Nat.mul_left_cancel (by omega : 0 < a₁) (by rw [← hy_eq, hk]; ring)⟩
          have hb₂_dvd_y : b₂ ∣ y := by
            obtain ⟨k, hk⟩ := hc₂x
            exact ⟨k, Nat.mul_left_cancel (by omega : 0 < a₁) (by rw [← hy_eq, hk]; ring)⟩
          have hbe : b₁ = b₂ := (Tsub a₁ ha₁).disj j b₁ hb₁ b₂ hb₂ y hyIcc hb₁_dvd_y hb₂_dvd_y
          rw [hbe]
      have hC_nested : ∀ (ℓ : ℕ) (h : ℓ + 1 < m + 2), ∀ c ∈ C ⟨ℓ + 1, h⟩,
          ∃ p ∈ C ⟨ℓ, Nat.lt_trans (Nat.lt_succ_self ℓ) h⟩, p ∣ c ∧ p < c := by
        intro ℓ h c hc
        cases ℓ with
        | zero =>
          have hfin : (⟨0 + 1, h⟩ : Fin (m + 2)) = (0 : Fin (m + 1)).succ := rfl
          rw [hfin] at hc
          simp only [C, Fin.cons_succ, Finset.mem_biUnion, Finset.mem_attach, true_and,
            Finset.mem_image] at hc
          obtain ⟨⟨a, ha⟩, b, hb, rfl⟩ := hc
          have ha2 : 2 ≤ a := (Finset.mem_Icc.mp (hCtop_sub ha)).1
          have hb2 : 2 ≤ b := (Finset.mem_Icc.mp ((Tsub a ha).subset_Icc 0 hb)).1
          refine ⟨a, ha, dvd_mul_right a b, ?_⟩
          nlinarith
        | succ k =>
          have hfin1 : (⟨k + 1 + 1, h⟩ : Fin (m + 2)) = (⟨k + 1, by omega⟩ : Fin (m + 1)).succ := rfl
          have hfin0 : (⟨k + 1, Nat.lt_trans (Nat.lt_succ_self (k + 1)) h⟩ : Fin (m + 2)) =
              (⟨k, by omega⟩ : Fin (m + 1)).succ := rfl
          rw [hfin1] at hc
          simp only [C, Fin.cons_succ, Finset.mem_biUnion, Finset.mem_attach, true_and,
            Finset.mem_image] at hc
          obtain ⟨⟨a, ha⟩, b, hb, rfl⟩ := hc
          obtain ⟨p₀, hp₀C, hp₀dvd, hp₀lt⟩ := (Tsub a ha).nested k (by omega) b hb
          have ha2 : 2 ≤ a := (Finset.mem_Icc.mp (hCtop_sub ha)).1
          refine ⟨a * p₀, ?_, mul_dvd_mul_left a hp₀dvd, Nat.mul_lt_mul_of_pos_left hp₀lt (by omega)⟩
          rw [hfin0]
          simp only [C, Fin.cons_succ, Finset.mem_biUnion, Finset.mem_attach, true_and,
            Finset.mem_image]
          exact ⟨⟨a, ha⟩, p₀, hp₀C, rfl⟩
      let T : BlockTree n (m + 2) := {
        hr := by omega
        C := C
        Kmin := Kmin
        Mmax := Mmax
        subset_Icc := hC_sub
        Kmin_pos := fun ℓ => by
          refine Fin.cases ?_ ?_ ℓ
          · simp only [Kmin, Fin.cons_zero]; omega
          · intro j; exact hKmin_pos j
        cone_bounds := hC_bnds
        disj := hC_disj
        nested := hC_nested
      }
      refine ⟨T, rfl, rfl, ?_⟩
      -- Uncovered bound at last level ⟨m + 1, _⟩
      let ℓ_last : Fin (m + 2) := ⟨m + 2 - 1, by omega⟩
      let Uncov := Finset.Icc 2 n \ (T.C ℓ_last).biUnion (cone n)
      let Uncov_top := Finset.Icc 2 n \ C_top.biUnion (cone n)
      let Uncov_sub : ∀ a ∈ C_top, Finset ℕ := fun a ha =>
        Finset.Icc 2 (n / a) \ ((Tsub a ha).C ⟨m, by omega⟩).biUnion (cone (n / a))
      have hUncov_in : Uncov ⊆ Uncov_top ∪ C_top ∪
          (C_top.attach.biUnion fun a => (Uncov_sub a.1 a.2).image (a.1 * ·)) := by
        intro x hx
        have hxIcc := (Finset.mem_sdiff.mp hx).1
        have hxnot := (Finset.mem_sdiff.mp hx).2
        by_cases hxtop : x ∈ C_top.biUnion (cone n)
        · obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.mp hxtop
          have ha2 := (Finset.mem_Icc.mp (hCtop_sub ha)).1
          rw [mem_cone_iff ha2] at hxa
          obtain ⟨y, rfl⟩ := hxa.2
          have hy_pos : 0 < y := by
            by_contra hy0
            have : y = 0 := by omega
            subst this; have := (Finset.mem_Icc.mp hxIcc).1; omega
          by_cases hy1 : y = 1
          · subst hy1
            exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simpa using ha))
          · have hy2 : 2 ≤ y := by omega
            have hyn : y ≤ n / a := (Nat.le_div_iff_mul_le (by omega)).mpr (by
              have := (Finset.mem_Icc.mp hxIcc).2; linarith)
            refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _,
              Finset.mem_image.mpr ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hy2, hyn⟩, ?_⟩, rfl⟩⟩)
            intro hycov
            obtain ⟨b, hb, hyb⟩ := Finset.mem_biUnion.mp hycov
            have hb2 := (Finset.mem_Icc.mp ((Tsub a ha).subset_Icc ⟨m, by omega⟩ hb)).1
            rw [mem_cone_iff hb2] at hyb
            have hab_C : a * b ∈ T.C ℓ_last := by
              have hlast_eq : ℓ_last = (⟨m, by omega⟩ : Fin (m + 1)).succ := by ext; simp [ℓ_last]
              rw [hlast_eq]
              simp only [T, C, Fin.cons_succ, Finset.mem_biUnion, Finset.mem_attach, true_and,
                Finset.mem_image]
              exact ⟨⟨a, ha⟩, b, hb, rfl⟩
            have hab_2 : 2 ≤ a * b := by nlinarith
            apply hxnot
            refine Finset.mem_biUnion.mpr ⟨a * b, hab_C, (mem_cone_iff hab_2).mpr ⟨hxIcc, ?_⟩⟩
            exact mul_dvd_mul_left a hyb.2
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxIcc, hxtop⟩))
      have hCtop_card : (C_top.card : ℝ) ≤ (δ / 2) * (n : ℝ) := by
        have hsum_cone : C_top.card * K_top ≤ n := by
          have hdisj_c : (C_top : Set ℕ).PairwiseDisjoint (cone n) := by
            intro c₁ hc₁ c₂ hc₂ hne
            dsimp [Function.onFun]
            rw [Finset.disjoint_left]
            intro x hx₁ hx₂
            rw [mem_cone_iff (Finset.mem_Icc.mp (hCtop_sub hc₁)).1] at hx₁
            rw [mem_cone_iff (Finset.mem_Icc.mp (hCtop_sub hc₂)).1] at hx₂
            exact hne (hCtop_disj c₁ hc₁ c₂ hc₂ x hx₁.1 hx₁.2 hx₂.2)
          have hsub_c : C_top.biUnion (cone n) ⊆ Finset.Icc 2 n := by
            intro x hx
            obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.mp hx
            exact ((mem_cone_iff (Finset.mem_Icc.mp (hCtop_sub hc)).1).mp hxc).1
          calc C_top.card * K_top = ∑ _ ∈ C_top, K_top := by simp
            _ ≤ ∑ c ∈ C_top, (n / c) := Finset.sum_le_sum fun c hc => (hCtop_bnds c hc).1
            _ = ∑ c ∈ C_top, (cone n c).card := Finset.sum_congr rfl fun c hc =>
                (card_cone (by have := (Finset.mem_Icc.mp (hCtop_sub hc)).1; omega)).symm
            _ = (C_top.biUnion (cone n)).card := (Finset.card_biUnion hdisj_c).symm
            _ ≤ (Finset.Icc 2 n).card := Finset.card_le_card hsub_c
            _ ≤ n := by simp
        have hK_pos : (0 : ℝ) < (K_top : ℝ) := by exact_mod_cast (by omega : 0 < K_top)
        have hreal : (C_top.card : ℝ) ≤ (n : ℝ) / (K_top : ℝ) := by
          rw [le_div_iff₀ hK_pos]
          exact_mod_cast hsum_cone
        have hinv : 1 / (K_top : ℝ) ≤ δ / 2 := by
          rw [one_div_le hK_pos (by linarith)]
          linarith [hK_top_2delta]
        calc (C_top.card : ℝ) ≤ (n : ℝ) * (1 / (K_top : ℝ)) := by simpa [div_eq_mul_inv] using hreal
          _ ≤ (n : ℝ) * (δ / 2) := mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg _)
          _ = (δ / 2) * (n : ℝ) := by ring
      have hbi_card : ((C_top.attach.biUnion fun a => (Uncov_sub a.1 a.2).image (a.1 * ·)).card : ℝ) ≤
          ((m + 1 : ℕ) : ℝ) * δ * (n : ℝ) := by
        have hsum_nat : (C_top.attach.biUnion fun a => (Uncov_sub a.1 a.2).image (a.1 * ·)).card ≤
            ∑ a ∈ C_top.attach, (Uncov_sub a.1 a.2).card :=
          le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun _ _ => Finset.card_image_le)
        have hsum_real : ((C_top.attach.biUnion fun a => (Uncov_sub a.1 a.2).image (a.1 * ·)).card : ℝ) ≤
            ∑ a ∈ C_top.attach, ((Uncov_sub a.1 a.2).card : ℝ) := by
          have : ((C_top.attach.biUnion fun a => (Uncov_sub a.1 a.2).image (a.1 * ·)).card : ℝ) ≤
              ((∑ a ∈ C_top.attach, (Uncov_sub a.1 a.2).card : ℕ) : ℝ) := by exact_mod_cast hsum_nat
          simpa using this
        have heach : ∀ a ∈ C_top.attach, ((Uncov_sub a.1 a.2).card : ℝ) ≤
            ((m + 1 : ℕ) : ℝ) * δ * ((n / a.1 : ℕ) : ℝ) := by
          intro a _
          exact (hTsub_spec a.1 a.2).2.2
        have hsum_cones : ∑ a ∈ C_top, (n / a) ≤ n := by
          have hdisj_c : (C_top : Set ℕ).PairwiseDisjoint (cone n) := by
            intro c₁ hc₁ c₂ hc₂ hne
            dsimp [Function.onFun]
            rw [Finset.disjoint_left]
            intro x hx₁ hx₂
            rw [mem_cone_iff (Finset.mem_Icc.mp (hCtop_sub hc₁)).1] at hx₁
            rw [mem_cone_iff (Finset.mem_Icc.mp (hCtop_sub hc₂)).1] at hx₂
            exact hne (hCtop_disj c₁ hc₁ c₂ hc₂ x hx₁.1 hx₁.2 hx₂.2)
          have hsub_c : C_top.biUnion (cone n) ⊆ Finset.Icc 2 n := by
            intro x hx
            obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.mp hx
            exact ((mem_cone_iff (Finset.mem_Icc.mp (hCtop_sub hc)).1).mp hxc).1
          calc ∑ c ∈ C_top, (n / c)
              = ∑ c ∈ C_top, (cone n c).card := Finset.sum_congr rfl fun c hc =>
                  (card_cone (by have := (Finset.mem_Icc.mp (hCtop_sub hc)).1; omega)).symm
            _ = (C_top.biUnion (cone n)).card := (Finset.card_biUnion hdisj_c).symm
            _ ≤ (Finset.Icc 2 n).card := Finset.card_le_card hsub_c
            _ ≤ n := by simp
        calc ((C_top.attach.biUnion fun a => (Uncov_sub a.1 a.2).image (a.1 * ·)).card : ℝ)
            ≤ ∑ a ∈ C_top.attach, ((Uncov_sub a.1 a.2).card : ℝ) := hsum_real
          _ ≤ ∑ a ∈ C_top.attach, ((m + 1 : ℕ) : ℝ) * δ * ((n / a.1 : ℕ) : ℝ) :=
              Finset.sum_le_sum heach
          _ = ((m + 1 : ℕ) : ℝ) * δ * ∑ a ∈ C_top, ((n / a : ℕ) : ℝ) := by
              rw [Finset.sum_attach C_top (fun a => ((m + 1 : ℕ) : ℝ) * δ * ((n / a : ℕ) : ℝ)),
                ← Finset.mul_sum]
          _ ≤ ((m + 1 : ℕ) : ℝ) * δ * (n : ℝ) := by
              refine mul_le_mul_of_nonneg_left (by exact_mod_cast hsum_cones) (by positivity)
      have hUncov_nat : Uncov.card ≤ Uncov_top.card + C_top.card +
          (C_top.attach.biUnion fun a => (Uncov_sub a.1 a.2).image (a.1 * ·)).card := by
        have h0 := Finset.card_le_card hUncov_in
        have h1 := Finset.card_union_le (Uncov_top ∪ C_top)
          (C_top.attach.biUnion fun a => (Uncov_sub a.1 a.2).image (a.1 * ·))
        have h2 := Finset.card_union_le Uncov_top C_top
        omega
      have hUncov_real : (Uncov.card : ℝ) ≤
          (Uncov_top.card : ℝ) + (C_top.card : ℝ) +
            ((C_top.attach.biUnion fun a => (Uncov_sub a.1 a.2).image (a.1 * ·)).card : ℝ) := by
        exact_mod_cast hUncov_nat
      have hfin_cast : ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      change (Uncov.card : ℝ) ≤ ((m + 2 : ℕ) : ℝ) * δ * (n : ℝ)
      rw [hfin_cast]
      linarith

/-! ## Section 6: Main Theorems (`L(n) = o(n)`, Part (i) Disproof, Part (ii) Disproof) -/

theorem L_o_n : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, (L n : ℝ) < ε * n := by
  intro ε hε
  obtain ⟨r, hr_pow⟩ := exists_pow_lt_of_lt_one (by linarith : 0 < ε / 4) (by norm_num : (1 / 2 : ℝ) < 1)
  let r' := max 1 r
  have hr1 : 1 ≤ r' := le_max_left _ _
  have hr_half : (1 : ℝ) / (2 : ℝ) ^ r' < ε / 4 := by
    have h1 : (1 / 2 : ℝ) ^ r' ≤ (1 / 2 : ℝ) ^ r :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right _ _)
    rw [one_div_pow, one_div] at h1
    rw [one_div]
    exact lt_of_le_of_lt h1 hr_pow
  let δ : ℝ := ε / (4 * ((r' : ℝ) + (r' : ℝ) ^ 2 + 1))
  have hδ : 0 < δ := by positivity
  let Kbot : ℕ := max 2 (Nat.ceil (8 / ε) + 1)
  have hKbot : 2 ≤ Kbot := le_max_left _ _
  have hKbot_eps : (1 : ℝ) / (Kbot : ℝ) < ε / 4 := by
    have hceil := Nat.le_ceil (8 / ε)
    have hlt : 8 / ε < (Kbot : ℝ) := by
      have : Nat.ceil (8 / ε) < Kbot := by omega
      exact lt_of_le_of_lt hceil (by exact_mod_cast this)
    have hKpos : (0 : ℝ) < (Kbot : ℝ) := by exact_mod_cast (by omega : 0 < Kbot)
    have h1 : (1 : ℝ) / (Kbot : ℝ) < ε / 8 := by
      rw [div_lt_div_iff₀ hKpos (by norm_num), one_mul]
      rw [div_lt_iff₀ hε] at hlt
      linarith
    linarith
  obtain ⟨Kmin, Mmax, N₀, hN₀, hKmin_pos, hKbot_le, hsum_le, htree⟩ :=
    exists_blockTree r' hr1 δ hδ Kbot hKbot
  let M_sum : ℝ := ∑ ℓ : Fin r', (Mmax ℓ : ℝ)
  let N₁ : ℕ := max N₀ (Nat.ceil ((M_sum + 1) / δ) + 1)
  rw [eventually_atTop]
  refine ⟨N₁, fun n hn => ?_⟩
  have hn₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨T, hTK, hTM, huncov⟩ := htree n hn₀
  have hL := gameLength_le_of_blockTree T
  rw [hTK, hTM] at hL
  have huncov_le : ((Finset.Icc 2 n \ (T.C ⟨r' - 1, by omega⟩).biUnion (cone n)).card : ℝ) ≤
      (r' : ℝ) * δ * (n : ℝ) := huncov
  have hdouble_sum :
      ∑ ℓ : Fin r', (1 + ∑ j ∈ Finset.univ.filter (· < ℓ), (n : ℝ) / (Kmin j : ℝ)) * (Mmax ℓ : ℝ) ≤
      M_sum + (n : ℝ) * ((r' : ℝ) ^ 2 * δ) := by
    have hrew : ∑ ℓ : Fin r', (1 + ∑ j ∈ Finset.univ.filter (· < ℓ), (n : ℝ) / (Kmin j : ℝ)) * (Mmax ℓ : ℝ) =
        M_sum + (n : ℝ) * ∑ ℓ : Fin r', ∑ j ∈ Finset.univ.filter (· < ℓ), (Mmax ℓ : ℝ) / (Kmin j : ℝ) := by
      simp_rw [add_mul, one_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hrew]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hn_pos.le)
    calc ∑ ℓ : Fin r', ∑ j ∈ Finset.univ.filter (· < ℓ), (Mmax ℓ : ℝ) / (Kmin j : ℝ)
        ≤ ∑ ℓ : Fin r', (ℓ.val : ℝ) * δ := Finset.sum_le_sum fun ℓ _ => hsum_le ℓ
      _ ≤ ∑ _ : Fin r', (r' : ℝ) * δ := Finset.sum_le_sum fun ℓ _ =>
          mul_le_mul_of_nonneg_right (by exact_mod_cast ℓ.isLt.le) hδ.le
      _ = (r' : ℝ) ^ 2 * δ := by simp [sq]; ring
  have hMsum_lt : M_sum < δ * (n : ℝ) := by
    have hceil := Nat.le_ceil ((M_sum + 1) / δ)
    have hle : Nat.ceil ((M_sum + 1) / δ) < n := by
      have : Nat.ceil ((M_sum + 1) / δ) + 1 ≤ N₁ := le_max_right _ _
      omega
    have hlt : (M_sum + 1) / δ < (n : ℝ) := lt_of_le_of_lt hceil (by exact_mod_cast hle)
    rw [div_lt_iff₀ hδ] at hlt
    linarith
  have hn_half : (n : ℝ) / (2 : ℝ) ^ r' < (ε / 4) * (n : ℝ) := by
    rw [div_eq_mul_inv, mul_comm (n : ℝ)]
    exact mul_lt_mul_of_pos_right (by simpa [one_div] using hr_half) hn_pos
  have hn_Kbot : (n : ℝ) / (Kmin ⟨r' - 1, by omega⟩ : ℝ) < (ε / 4) * (n : ℝ) := by
    have h1 : (n : ℝ) / (Kmin ⟨r' - 1, by omega⟩ : ℝ) ≤ (n : ℝ) / (Kbot : ℝ) :=
      div_le_div_of_nonneg_left hn_pos.le (by exact_mod_cast (by omega : 0 < Kbot))
        (by exact_mod_cast hKbot_le)
    have h2 : (n : ℝ) / (Kbot : ℝ) < (ε / 4) * (n : ℝ) := by
      rw [div_eq_mul_inv, mul_comm (n : ℝ)]
      exact mul_lt_mul_of_pos_right (by simpa [one_div] using hKbot_eps) hn_pos
    exact lt_of_le_of_lt h1 h2
  have hdelta_sum : ((r' : ℝ) + (r' : ℝ) ^ 2 + 1) * δ * (n : ℝ) ≤ (ε / 4) * (n : ℝ) := by
    have h1 : ((r' : ℝ) + (r' : ℝ) ^ 2 + 1) * δ = ε / 4 := by
      dsimp [δ]
      have hpos : (0 : ℝ) < (r' : ℝ) + (r' : ℝ) ^ 2 + 1 := by positivity
      field_simp [hpos.ne']
    rw [h1]
  linarith

/-- Main Disproof of Erdős Problem #872 Part (i): `¬ ∃ ε > 0, ∀ᶠ n in atTop, (L n : ℝ) ≥ ε * n`. -/
theorem erdos_872_part_i_disproof :
    ¬ ∃ ε > (0 : ℝ), ∀ᶠ n in atTop, (L n : ℝ) ≥ ε * n := by
  rintro ⟨ε, hε, hge⟩
  have hlt := L_o_n ε hε
  obtain ⟨n, hn1, hn2⟩ := (hlt.and hge).exists
  linarith

/-- Disproof of Erdős Problem #872 Part (ii): `¬ ∀ ε > 0, ∀ᶠ n in atTop, (L n : ℝ) ≥ (1 - ε) * n / 2`. -/
theorem erdos_872_part_ii_disproof :
    ¬ ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, (L n : ℝ) ≥ (1 - ε) * n / 2 := by
  intro h
  apply erdos_872_part_i_disproof
  refine ⟨1 / 4, by norm_num, ?_⟩
  have h1 := h (1 / 2) (by norm_num)
  refine h1.mono fun n hn => ?_
  linarith

end
end Erdos872Solution



namespace Erdos872Bridge
noncomputable section

def toFC {n : ℕ} (p : Erdos872Solution.GamePos n) : Erdos872.GamePos n :=
  ⟨p.claimed, p.pool⟩

lemma isPrimitive_bridge : Erdos872Solution.IsPrimitive = Erdos872.IsPrimitive := rfl

lemma legalMoves_bridge {n : ℕ} (p : Erdos872Solution.GamePos n) :
    Erdos872Solution.legalMoves p = Erdos872.legalMoves (toFC p) := by
  ext x
  simp only [Erdos872Solution.legalMoves, Erdos872.legalMoves, Finset.mem_filter]
  rfl

lemma applyMove_bridge {n : ℕ} (p : Erdos872Solution.GamePos n) (x : ℕ) :
    toFC (Erdos872Solution.applyMove p x) = Erdos872.applyMove (toFC p) x := rfl

lemma startPos_bridge (n : ℕ) :
    toFC (Erdos872Solution.startPos n) = Erdos872.startPos n := rfl

lemma gameValueAux_bridge {n : ℕ} (fuel : ℕ) (turn : Bool) (p : Erdos872Solution.GamePos n) :
    Erdos872Solution.gameValueAux fuel turn p = Erdos872.gameValueAux fuel turn (toFC p) := by
  induction fuel generalizing turn p with
  | zero => rfl
  | succ fuel ih =>
    simp only [Erdos872Solution.gameValueAux, Erdos872.gameValueAux]
    have hm : Erdos872Solution.legalMoves p = Erdos872.legalMoves (toFC p) := legalMoves_bridge p
    have hf : (fun x => Erdos872Solution.gameValueAux fuel (!turn) (Erdos872Solution.applyMove p x)) =
        (fun x => Erdos872.gameValueAux fuel (!turn) (Erdos872.applyMove (toFC p) x)) :=
      funext fun x => by
        rw [ih (!turn) (Erdos872Solution.applyMove p x), applyMove_bridge]
    simp_rw [hm, hf]
    split_ifs <;> rfl

lemma gameLength_bridge {n : ℕ} (p : Erdos872Solution.GamePos n) :
    Erdos872Solution.gameLength p = Erdos872.gameLength (toFC p) :=
  gameValueAux_bridge p.pool.card true p

lemma L_bridge : Erdos872Solution.L = Erdos872.L := by
  funext n
  exact gameLength_bridge (Erdos872Solution.startPos n)

end
end Erdos872Bridge

theorem OMA.disproof : ¬ (type_of% @Erdos872.erdos_872.parts.i) := by
  change ¬ ∃ ε > (0 : ℝ), ∀ᶠ n in Filter.atTop, (Erdos872.L n : ℝ) ≥ ε * n
  rw [← Erdos872Bridge.L_bridge]
  exact Erdos872Solution.erdos_872_part_i_disproof
