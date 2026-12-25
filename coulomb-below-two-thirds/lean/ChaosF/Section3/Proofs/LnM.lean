module

public import ChaosF.Section3.Proofs.LnM2

/-! # Part F, Section 3: step 3 of `la_mix`: the summed mixing bound `la_mix_sum`

For a finite set `S` of distinct points (`x` injective on `S`) with all distances `≤ 2^n₀ ε`:
`Σ_i Σ_{j≠i} Σ_{l≠i} μ(|x_i-x_j|) F(x_i-x_l) ≤ 1776 (1+n₀) (Σ_{i≠l} F_il + T)`, where
`T = Σ_{(i,j,l) distinct} p(x_i,x_j;x_l)`.  The sums over distinct triples are invariant under the
permutations of the triple (`sum3_cyc`, `sum3_swap`, `sum3_rev`), which makes all symmetrisations
one-line consequences. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF

variable {ι : Type*} [DecidableEq ι]

/-- The pressure term on a distinct triple (zero otherwise). -/
noncomputable def la_hT (ζ : ℝ → ℝ) (q ε : ℝ) (x : ι → Pos) (a b c : ι) : ℝ :=
  if a ≠ b ∧ a ≠ c ∧ b ≠ c then la_p ζ q ε (x a) (x b) (x c) else 0

/-- `T = Σ_{(i,j,l) distinct} p(x_i, x_j; x_l)` over `S`. -/
noncomputable def la_T3 (ζ : ℝ → ℝ) (q ε : ℝ) (x : ι → Pos) (S : Finset ι) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S, ∑ l ∈ S, la_hT ζ q ε x i j l

lemma sum3_cyc (S : Finset ι) (h : ι → ι → ι → ℝ) :
    ∑ i ∈ S, ∑ j ∈ S, ∑ l ∈ S, h j l i = ∑ i ∈ S, ∑ j ∈ S, ∑ l ∈ S, h i j l := by
  calc ∑ i ∈ S, ∑ j ∈ S, ∑ l ∈ S, h j l i = ∑ j ∈ S, ∑ i ∈ S, ∑ l ∈ S, h j l i :=
        Finset.sum_comm
    _ = ∑ j ∈ S, ∑ l ∈ S, ∑ i ∈ S, h j l i :=
        Finset.sum_congr rfl (fun j _ => Finset.sum_comm)
    _ = ∑ i ∈ S, ∑ j ∈ S, ∑ l ∈ S, h i j l := rfl

lemma sum3_swap (S : Finset ι) (h : ι → ι → ι → ℝ) :
    ∑ i ∈ S, ∑ j ∈ S, ∑ l ∈ S, h i l j = ∑ i ∈ S, ∑ j ∈ S, ∑ l ∈ S, h i j l :=
  Finset.sum_congr rfl (fun i _ => Finset.sum_comm)

lemma sum3_rev (S : Finset ι) (h : ι → ι → ι → ℝ) :
    ∑ i ∈ S, ∑ j ∈ S, ∑ l ∈ S, h l j i = ∑ i ∈ S, ∑ j ∈ S, ∑ l ∈ S, h i j l := by
  calc ∑ i ∈ S, ∑ j ∈ S, ∑ l ∈ S, h l j i = ∑ j ∈ S, ∑ i ∈ S, ∑ l ∈ S, h l j i :=
        Finset.sum_comm
    _ = ∑ j ∈ S, ∑ l ∈ S, ∑ i ∈ S, h l j i :=
        Finset.sum_congr rfl (fun j _ => Finset.sum_comm)
    _ = ∑ l ∈ S, ∑ j ∈ S, ∑ i ∈ S, h l j i := Finset.sum_comm
    _ = ∑ i ∈ S, ∑ j ∈ S, ∑ l ∈ S, h i j l := rfl

lemma la_ite_iff {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) (a : ℝ) :
    (if p then a else 0) = (if q then a else 0) := by
  by_cases hp : p
  · rw [if_pos hp, if_pos (h.mp hp)]
  · rw [if_neg hp, if_neg (fun hq => hp (h.mpr hq))]

lemma D_cyc (i j l : ι) : (i ≠ j ∧ i ≠ l ∧ j ≠ l) ↔ (j ≠ l ∧ j ≠ i ∧ l ≠ i) := by
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h3, fun h => h1 h.symm, fun h => h2 h.symm⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨fun h => h2 h.symm, fun h => h3 h.symm, h1⟩

lemma D_swap (i j l : ι) : (i ≠ j ∧ i ≠ l ∧ j ≠ l) ↔ (i ≠ l ∧ i ≠ j ∧ l ≠ j) := by
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, fun h => h3 h.symm⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, fun h => h3 h.symm⟩

lemma D_rev (i j l : ι) : (i ≠ j ∧ i ≠ l ∧ j ≠ l) ↔ (l ≠ j ∧ l ≠ i ∧ j ≠ i) := by
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨fun h => h3 h.symm, fun h => h2 h.symm, fun h => h1 h.symm⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨fun h => h3 h.symm, fun h => h2 h.symm, fun h => h1 h.symm⟩

/-- `Σ_{distinct} S3(i,j,l) = 3T`. -/
lemma la_S3_sum_ijl {ζ : ℝ → ℝ} (q ε : ℝ) (x : ι → Pos) (S : Finset ι) :
    ∑ i ∈ S, ∑ j ∈ S, ∑ l ∈ S, (if i ≠ j ∧ i ≠ l ∧ j ≠ l then la_S3 ζ q ε x i j l else 0)
      = 3 * la_T3 ζ q ε x S := by
  have pw : ∀ i j l : ι, (if i ≠ j ∧ i ≠ l ∧ j ≠ l then la_S3 ζ q ε x i j l else 0)
      = la_hT ζ q ε x i j l + la_hT ζ q ε x j l i + la_hT ζ q ε x i l j := by
    intro i j l
    by_cases hD : i ≠ j ∧ i ≠ l ∧ j ≠ l
    · have h1 : la_hT ζ q ε x j l i = la_p ζ q ε (x j) (x l) (x i) := by
        unfold la_hT; rw [if_pos (D_cyc i j l |>.mp hD)]
      have h2 : la_hT ζ q ε x i l j = la_p ζ q ε (x i) (x l) (x j) := by
        unfold la_hT; rw [if_pos (D_swap i j l |>.mp hD)]
      have h0 : la_hT ζ q ε x i j l = la_p ζ q ε (x i) (x j) (x l) := by
        unfold la_hT; rw [if_pos hD]
      rw [if_pos hD, h0, h1, h2]; unfold la_S3; ring
    · have h0 : la_hT ζ q ε x i j l = 0 := by unfold la_hT; rw [if_neg hD]
      have h1 : la_hT ζ q ε x j l i = 0 := by
        unfold la_hT; rw [if_neg (fun hh => hD ((D_cyc i j l).mpr hh))]
      have h2 : la_hT ζ q ε x i l j = 0 := by
        unfold la_hT; rw [if_neg (fun hh => hD ((D_swap i j l).mpr hh))]
      rw [if_neg hD, h0, h1, h2]; ring
  calc ∑ i ∈ S, ∑ j ∈ S, ∑ l ∈ S, (if i ≠ j ∧ i ≠ l ∧ j ≠ l then la_S3 ζ q ε x i j l else 0)
      = ∑ i ∈ S, ∑ j ∈ S, ∑ l ∈ S, (la_hT ζ q ε x i j l + la_hT ζ q ε x j l i
          + la_hT ζ q ε x i l j) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun l _ => pw i j l
    _ = ∑ i ∈ S, ∑ j ∈ S, ∑ l ∈ S, la_hT ζ q ε x i j l + ∑ i ∈ S, ∑ j ∈ S, ∑ l ∈ S, la_hT ζ q ε x j l i
          + ∑ i ∈ S, ∑ j ∈ S, ∑ l ∈ S, la_hT ζ q ε x i l j := by
        simp only [Finset.sum_add_distrib]
    _ = 3 * la_T3 ζ q ε x S := by
        rw [sum3_cyc S (la_hT ζ q ε x), sum3_swap S (la_hT ζ q ε x)]
        unfold la_T3; ring

/-- `Σ_{distinct} S3(i,l,j) = 3T`. -/
lemma la_S3_sum_ilj {ζ : ℝ → ℝ} (q ε : ℝ) (x : ι → Pos) (S : Finset ι) :
    ∑ i ∈ S, ∑ j ∈ S, ∑ l ∈ S, (if i ≠ j ∧ i ≠ l ∧ j ≠ l then la_S3 ζ q ε x i l j else 0)
      = 3 * la_T3 ζ q ε x S := by
  have pw : ∀ i j l : ι, (if i ≠ j ∧ i ≠ l ∧ j ≠ l then la_S3 ζ q ε x i l j else 0)
      = la_hT ζ q ε x i l j + la_hT ζ q ε x l j i + la_hT ζ q ε x i j l := by
    intro i j l
    by_cases hD : i ≠ j ∧ i ≠ l ∧ j ≠ l
    · have h1 : la_hT ζ q ε x l j i = la_p ζ q ε (x l) (x j) (x i) := by
        unfold la_hT; rw [if_pos ((D_rev i j l).mp hD)]
      have h2 : la_hT ζ q ε x i l j = la_p ζ q ε (x i) (x l) (x j) := by
        unfold la_hT; rw [if_pos ((D_swap i j l).mp hD)]
      have h0 : la_hT ζ q ε x i j l = la_p ζ q ε (x i) (x j) (x l) := by
        unfold la_hT; rw [if_pos hD]
      rw [if_pos hD, h0, h1, h2]; unfold la_S3; ring
    · have h0 : la_hT ζ q ε x i j l = 0 := by unfold la_hT; rw [if_neg hD]
      have h1 : la_hT ζ q ε x l j i = 0 := by
        unfold la_hT; rw [if_neg (fun hh => hD ((D_rev i j l).mpr hh))]
      have h2 : la_hT ζ q ε x i l j = 0 := by
        unfold la_hT; rw [if_neg (fun hh => hD ((D_swap i j l).mpr hh))]
      rw [if_neg hD, h0, h1, h2]; ring
  calc ∑ i ∈ S, ∑ j ∈ S, ∑ l ∈ S, (if i ≠ j ∧ i ≠ l ∧ j ≠ l then la_S3 ζ q ε x i l j else 0)
      = ∑ i ∈ S, ∑ j ∈ S, ∑ l ∈ S, (la_hT ζ q ε x i l j + la_hT ζ q ε x l j i
          + la_hT ζ q ε x i j l) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun l _ => pw i j l
    _ = ∑ i ∈ S, ∑ j ∈ S, ∑ l ∈ S, la_hT ζ q ε x i l j + ∑ i ∈ S, ∑ j ∈ S, ∑ l ∈ S, la_hT ζ q ε x l j i
          + ∑ i ∈ S, ∑ j ∈ S, ∑ l ∈ S, la_hT ζ q ε x i j l := by
        simp only [Finset.sum_add_distrib]
    _ = 3 * la_T3 ζ q ε x S := by
        rw [sum3_swap S (la_hT ζ q ε x), sum3_rev S (la_hT ζ q ε x)]
        unfold la_T3; ring

lemma la_T3_nonneg {ζ : ℝ → ℝ} {q ε : ℝ} (hq : 0 ≤ q) (hε : 0 < ε) {S : Finset ι} {x : ι → Pos}
    (hinj : ∀ a ∈ S, ∀ b ∈ S, x a = x b → a = b) : 0 ≤ la_T3 ζ q ε x S := by
  unfold la_T3 la_hT
  apply Finset.sum_nonneg; intro i hi; apply Finset.sum_nonneg; intro j hj
  apply Finset.sum_nonneg; intro l hl
  split_ifs with hg
  · exact la_p_nonneg hq hε (fun h => hg.1 (hinj i hi j hj h)) (fun h => hg.2.1 (hinj i hi l hl h))
      (fun h => hg.2.2 (hinj j hj l hl h))
  · exact le_rfl

/-- Pointwise step 1 of the summed bound: `la_mix_pt` for distinct labels, the diagonal `j = l`
bounded by `F`, and the bad term kept. -/
lemma la_mix_term {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {q ε : ℝ} (hq : 0 < q) (hε : 0 < ε)
    {S : Finset ι} {x : ι → Pos} (hinj : ∀ a ∈ S, ∀ b ∈ S, x a = x b → a = b)
    {i j l : ι} (hi : i ∈ S) (hj : j ∈ S) (hl : l ∈ S) :
    (if i ≠ j ∧ i ≠ l then la_mu ε ‖x i - x j‖ * la_F ζ q ε (x i - x l) else 0)
      ≤ (if j = l then (if i ≠ l then la_F ζ q ε (x i - x l) else 0) else 0)
        + 144 * (if i ≠ j ∧ i ≠ l ∧ j ≠ l then la_S3 ζ q ε x i l j else 0)
        + (if i ≠ j ∧ i ≠ l ∧ ‖x i - x l‖ < ε ∧ ε < ‖x i - x j‖ then
            la_mu ε ‖x i - x j‖ * la_F ζ q ε (x i - x l) else 0) := by
  have hq0 : 0 ≤ q := hq.le
  have hF0 := la_F_nonneg (ζ := ζ) (ε := ε) hq0 (x i - x l)
  have hμ0 := la_mu_nonneg hε (norm_nonneg (x i - x j))
  have hbad0 : 0 ≤ (if i ≠ j ∧ i ≠ l ∧ ‖x i - x l‖ < ε ∧ ε < ‖x i - x j‖ then
      la_mu ε ‖x i - x j‖ * la_F ζ q ε (x i - x l) else 0) := by
    split_ifs
    · exact mul_nonneg hμ0 hF0
    · exact le_rfl
  by_cases h : i ≠ j ∧ i ≠ l
  · rw [if_pos h]
    by_cases hjl : j = l
    · have key' : la_mu ε ‖x i - x j‖ * la_F ζ q ε (x i - x l) ≤ la_F ζ q ε (x i - x l) := by
        rw [hjl]; exact mul_le_of_le_one_left hF0 (la_mu_le_one hε (norm_nonneg _))
      rw [if_pos hjl, if_pos h.2,
        if_neg (show ¬(i ≠ j ∧ i ≠ l ∧ j ≠ l) from fun hh => hh.2.2 hjl)]
      linarith [key', hbad0]
    · have hab : x i ≠ x l := fun e => h.2 (hinj i hi l hl e)
      have hbc : x l ≠ x j := fun e => hjl (hinj l hl j hj e).symm
      have hac : x i ≠ x j := fun e => h.1 (hinj i hi j hj e)
      have hm := la_mix_pt hζ hq0 hε hab hbc hac
      have e1 : (if j = l then (if i ≠ l then la_F ζ q ε (x i - x l) else 0) else 0) = 0 :=
        if_neg hjl
      have e2 : (if i ≠ j ∧ i ≠ l ∧ j ≠ l then la_S3 ζ q ε x i l j else 0)
          = la_S3 ζ q ε x i l j := if_pos ⟨h.1, h.2, hjl⟩
      have e3 : (if i ≠ j ∧ i ≠ l ∧ ‖x i - x l‖ < ε ∧ ε < ‖x i - x j‖ then
            la_mu ε ‖x i - x j‖ * la_F ζ q ε (x i - x l) else 0)
          = (if ‖x i - x l‖ < ε ∧ ε < ‖x i - x j‖ then
            la_mu ε ‖x i - x j‖ * la_F ζ q ε (x i - x l) else 0) := by
        by_cases hc : ‖x i - x l‖ < ε ∧ ε < ‖x i - x j‖
        · rw [if_pos hc, if_pos ⟨h.1, h.2, hc⟩]
        · rw [if_neg hc, if_neg (fun hh => hc ⟨hh.2.2.1, hh.2.2.2⟩)]
      rw [e1, e2, e3, zero_add]
      unfold la_S3
      linarith [hm]
  · rw [if_neg h]
    have f1 : 0 ≤ (if j = l then (if i ≠ l then la_F ζ q ε (x i - x l) else 0) else 0) := by
      by_cases hjl : j = l <;> by_cases hil : i ≠ l <;> simp [hjl, hil, hF0]
    have f2 : (if i ≠ j ∧ i ≠ l ∧ j ≠ l then la_S3 ζ q ε x i l j else 0) = 0 :=
      if_neg (fun hh => h ⟨hh.1, hh.2.1⟩)
    have f3 : (if i ≠ j ∧ i ≠ l ∧ ‖x i - x l‖ < ε ∧ ε < ‖x i - x j‖ then
        la_mu ε ‖x i - x j‖ * la_F ζ q ε (x i - x l) else 0) = 0 :=
      if_neg (fun hh => h ⟨hh.1, hh.2.1⟩)
    rw [f2, f3]
    linarith [f1]

/-- Step 3: the summed mixing bound. -/
theorem la_mix_sum {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {q ε : ℝ} (hq : 0 < q) (hε : 0 < ε) (n₀ : ℕ)
    {S : Finset ι} {x : ι → Pos} (hinj : ∀ a ∈ S, ∀ b ∈ S, x a = x b → a = b)
    (hd : ∀ a ∈ S, ∀ b ∈ S, ‖x a - x b‖ ≤ 2 ^ n₀ * ε) :
    ∑ i ∈ S, ∑ j ∈ S, ∑ l ∈ S, (if i ≠ j ∧ i ≠ l then
        la_mu ε ‖x i - x j‖ * la_F ζ q ε (x i - x l) else 0)
      ≤ 1776 * (1 + (n₀ : ℝ)) * ((∑ i ∈ S, ∑ l ∈ S, (if i ≠ l then la_F ζ q ε (x i - x l) else 0))
          + la_T3 ζ q ε x S) := by
  have hq0 : 0 ≤ q := hq.le
  have hT := la_T3_nonneg (ζ := ζ) hq0 hε hinj
  have hPF : 0 ≤ ∑ i ∈ S, ∑ l ∈ S, (if i ≠ l then la_F ζ q ε (x i - x l) else 0) := by
    apply Finset.sum_nonneg; intro i _; apply Finset.sum_nonneg; intro l _
    split_ifs
    · exact la_F_nonneg hq0 _
    · exact le_rfl
  -- the three pieces
  have E1 : ∑ i ∈ S, ∑ j ∈ S, ∑ l ∈ S, (if j = l then (if i ≠ l then la_F ζ q ε (x i - x l)
      else 0) else 0) = ∑ i ∈ S, ∑ l ∈ S, (if i ≠ l then la_F ζ q ε (x i - x l) else 0) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => by
      rw [Finset.sum_ite_eq, if_pos hj]
  have M : ∑ i ∈ S, ∑ j ∈ S, ∑ l ∈ S, 144 * (if i ≠ j ∧ i ≠ l ∧ j ≠ l then
      la_S3 ζ q ε x i l j else 0) = 144 * (3 * la_T3 ζ q ε x S) := by
    rw [← la_S3_sum_ilj q ε x S, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.mul_sum]
  have hrow : ∑ i ∈ S, ∑ j ∈ S, ∑ l ∈ S, (if i ≠ j ∧ i ≠ l ∧ ‖x i - x l‖ < ε ∧ ε < ‖x i - x j‖ then
      la_mu ε ‖x i - x j‖ * la_F ζ q ε (x i - x l) else 0)
      ≤ ∑ i ∈ S, (n₀ : ℝ) * (6 * (∑ l ∈ S, (if i ≠ l then la_F ζ q ε (x i - x l) else 0))
        + 592 * ∑ j ∈ S, ∑ l ∈ S, (if i ≠ j ∧ i ≠ l ∧ j ≠ l then la_S3 ζ q ε x i j l
          else 0)) :=
    Finset.sum_le_sum fun i hi => la_row_bd hζ hq hε n₀ hinj hd hi
  have hrow2 : ∑ i ∈ S, (n₀ : ℝ) * (6 * (∑ l ∈ S, (if i ≠ l then la_F ζ q ε (x i - x l) else 0))
        + 592 * ∑ j ∈ S, ∑ l ∈ S, (if i ≠ j ∧ i ≠ l ∧ j ≠ l then la_S3 ζ q ε x i j l
          else 0))
      = (n₀ : ℝ) * (6 * (∑ i ∈ S, ∑ l ∈ S, (if i ≠ l then la_F ζ q ε (x i - x l) else 0))
          + 592 * (3 * la_T3 ζ q ε x S)) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      la_S3_sum_ijl q ε x S]
  calc ∑ i ∈ S, ∑ j ∈ S, ∑ l ∈ S, (if i ≠ j ∧ i ≠ l then
          la_mu ε ‖x i - x j‖ * la_F ζ q ε (x i - x l) else 0)
      ≤ ∑ i ∈ S, ∑ j ∈ S, ∑ l ∈ S, ((if j = l then (if i ≠ l then la_F ζ q ε (x i - x l)
          else 0) else 0) + 144 * (if i ≠ j ∧ i ≠ l ∧ j ≠ l then la_S3 ζ q ε x i l j else 0)
          + (if i ≠ j ∧ i ≠ l ∧ ‖x i - x l‖ < ε ∧ ε < ‖x i - x j‖ then
            la_mu ε ‖x i - x j‖ * la_F ζ q ε (x i - x l) else 0)) :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun l hl =>
          la_mix_term hζ hq hε hinj hi hj hl
    _ = ∑ i ∈ S, ∑ j ∈ S, ∑ l ∈ S, (if j = l then (if i ≠ l then la_F ζ q ε (x i - x l)
          else 0) else 0)
        + ∑ i ∈ S, ∑ j ∈ S, ∑ l ∈ S, 144 * (if i ≠ j ∧ i ≠ l ∧ j ≠ l then la_S3 ζ q ε x i l j
          else 0)
        + ∑ i ∈ S, ∑ j ∈ S, ∑ l ∈ S, (if i ≠ j ∧ i ≠ l ∧ ‖x i - x l‖ < ε ∧ ε < ‖x i - x j‖ then
            la_mu ε ‖x i - x j‖ * la_F ζ q ε (x i - x l) else 0) := by
        simp only [Finset.sum_add_distrib]
    _ ≤ 1776 * (1 + (n₀ : ℝ)) * ((∑ i ∈ S, ∑ l ∈ S, (if i ≠ l then la_F ζ q ε (x i - x l) else 0))
          + la_T3 ζ q ε x S) := by
        rw [E1, M]
        have hn : (0:ℝ) ≤ n₀ := Nat.cast_nonneg n₀
        nlinarith [hrow, hrow2, mul_nonneg hn hPF, mul_nonneg hn hT]

end ChaosF.Proofs

end
