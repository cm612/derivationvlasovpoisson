module

public import ChaosF.Section3.Proofs.LnSE

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse Real MeasureTheory Set Filter Topology

variable {ι : Type*} [DecidableEq ι]

/-- Estimate d1: the diagonal quadratic form dominates `K`. -/
lemma d1_DT {H V a t ε : ℝ} (hε : 0 < ε) (c : Phase) (z : ι → Phase) (A : Finset ι)
    (hinj : ∀ i ∈ A, ∀ j ∈ A, (z i).1 = (z j).1 → i = j) :
    la_KS H V a c t ε z A ≤ ∑ i ∈ A, ∑ j ∈ A, if i ≠ j then la_cw H V a c t (z i)
      * la_cw H V a c t (z j)
      * inner ℝ (la_DT ε ((z i).1 - (z j).1) ((z i).2 - (z j).2)) ((z i).2 - (z j).2) else 0 := by
  unfold la_KS
  refine Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun j hj => ?_))
  by_cases hij : i ≠ j
  · rw [if_pos hij, if_pos hij]
    have hx : (z i).1 - (z j).1 ≠ 0 := sub_ne_zero.mpr (fun h => hij (hinj i hi j hj h))
    have h := la_DT_lower hε hx ((z i).2 - (z j).2)
    have hc : 0 ≤ la_cw H V a c t (z i) * la_cw H V a c t (z j) :=
      mul_nonneg (la_cw_nonneg H V a c t _) (la_cw_nonneg H V a c t _)
    exact mul_le_mul_of_nonneg_left h hc
  · simp [hij]

/-- Estimate d2: the force part of `G'` is bounded below by `-9Λ m₁ FS`. -/
lemma d2_f {H V a t ε Λ : ℝ} (hε : 0 < ε) (hH : 0 < H) (hV : 0 < V) (hκ : |t - a| ≤ 3 * H) (hΛ : 0 ≤ Λ)
    (c : Phase) (z : ι → Phase) (f : ι → Pos) (A : Finset ι)
    (hg : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → la_g ε ‖(z i).1 - (z j).1‖ ≤ Λ) :
    -(9 * Λ * la_m1S H V a c t z A * la_FS H V a c t z f A)
      ≤ ∑ i ∈ A, ∑ j ∈ A, (if i ≠ j then la_cw H V a c t (z j)
          * inner ℝ (la_Bj H V a c t ε (z i) (z j)) (f i) else 0) := by
  have pw : ∀ i ∈ A, ∀ j ∈ A, -(9 * Λ * (la_ew H V a c t (z i) * ‖f i‖)
      * la_ew H V a c t (z j)) ≤ (if i ≠ j then la_cw H V a c t (z j)
          * inner ℝ (la_Bj H V a c t ε (z i) (z j)) (f i) else 0) := by
    intro i hi j hj
    by_cases hij : i ≠ j
    · rw [if_pos hij]
      have hT : ‖la_T ε ((z i).1 - (z j).1)‖ ≤ Λ := (la_T_norm_le hε _).trans (hg i hi j hj hij)
      have hb := la_cw_f_bd (c := c) (ε := ε) hH hV hκ hΛ (z i) (z j) hT
      have h1 : -(‖la_Bj H V a c t ε (z i) (z j)‖ * ‖f i‖)
          ≤ inner ℝ (la_Bj H V a c t ε (z i) (z j)) (f i) := by
        have := abs_real_inner_le_norm (la_Bj H V a c t ε (z i) (z j)) (f i)
        linarith [neg_abs_le (inner ℝ (la_Bj H V a c t ε (z i) (z j)) (f i))]
      have h2 := mul_le_mul_of_nonneg_left h1 (la_cw_nonneg H V a c t (z j))
      have h3 := mul_le_mul_of_nonneg_right hb (norm_nonneg (f i))
      nlinarith [h2, h3]
    · rw [if_neg hij]
      have : 0 ≤ 9 * Λ * (la_ew H V a c t (z i) * ‖f i‖) * la_ew H V a c t (z j) := by
        have := la_ew_nonneg H V a c t (z i)
        have := la_ew_nonneg H V a c t (z j)
        positivity
      linarith
  have hsum := Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun j hj => pw i hi j hj))
  have e : ∑ i ∈ A, ∑ j ∈ A, -(9 * Λ * (la_ew H V a c t (z i) * ‖f i‖)
      * la_ew H V a c t (z j)) = -(9 * Λ * la_m1S H V a c t z A * la_FS H V a c t z f A) := by
    unfold la_m1S la_FS
    simp only [Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    ring
  linarith [hsum, e]

lemma la_ew_le_m1 {H V a t : ℝ} (c : Phase) (z : ι → Phase) (A : Finset ι) {j : ι} (hj : j ∈ A) :
    la_ew H V a c t (z j) ≤ la_m1S H V a c t z A :=
  Finset.single_le_sum (f := fun k => la_ew H V a c t (z k))
    (fun k _ => la_ew_nonneg H V a c t (z k)) hj

/-- Estimate d3: the pair part, up to `4Λ m₁ 𝒟`. -/
lemma d3_pair {ζ : ℝ → ℝ} {q ε H V a t Λ : ℝ} (hq : 0 ≤ q) (hε : 0 < ε) (hH : 0 < H)
    (hV : 0 < V) (hκ : |t - a| ≤ 3 * H) (hΛ : 0 ≤ Λ) (c : Phase) (z : ι → Phase)
    (A : Finset ι) (hinj : ∀ i ∈ A, ∀ j ∈ A, (z i).1 = (z j).1 → i = j)
    (hg : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → la_g ε ‖(z i).1 - (z j).1‖ ≤ Λ) :
    la_PdS ζ q ε H V a c t z A - 4 * Λ * la_m1S H V a c t z A * la_DS ζ q ε H V a c t z A
      ≤ ∑ i ∈ A, ∑ j ∈ A, (if i ≠ j then la_cw H V a c t (z j) * la_F ζ q ε ((z i).1 - (z j).1)
          * inner ℝ (la_Bj H V a c t ε (z i) (z j)) (‖(z i).1 - (z j).1‖⁻¹ • ((z i).1 - (z j).1))
          else 0) := by
  have hpw : ∀ i ∈ A, ∀ j ∈ A, (if i ≠ j then la_cw H V a c t (z i) * la_cw H V a c t (z j)
      * la_F ζ q ε ((z i).1 - (z j).1) else 0)
      - (if i ≠ j then 4 * Λ * la_m1S H V a c t z A
        * ((min (relSize H (z i) (z j)) V / V) * (la_ew H V a c t (z i) + la_ew H V a c t (z j))
          * la_F ζ q ε ((z i).1 - (z j).1)) else 0) ≤ (if i ≠ j then la_cw H V a c t (z j)
          * la_F ζ q ε ((z i).1 - (z j).1)
          * inner ℝ (la_Bj H V a c t ε (z i) (z j)) (‖(z i).1 - (z j).1‖⁻¹ • ((z i).1 - (z j).1))
          else 0) := by
    intro i hi j hj
    by_cases hij : i ≠ j
    · rw [if_pos hij, if_pos hij, if_pos hij]
      have hT : ‖la_T ε ((z i).1 - (z j).1)‖ ≤ Λ := (la_T_norm_le hε _).trans (hg i hi j hj hij)
      have hp := la_pair_diag (c := c) (t := t) (a := a) (ε := ε) (Λ := Λ) hH hV hκ hε
        (fun h => hij (hinj i hi j hj h)) hT
      have hF := la_F_nonneg (ζ := ζ) (ε := ε) hq ((z i).1 - (z j).1)
      have hk := mul_le_mul_of_nonneg_right hp hF
      have hm : 0 ≤ min (relSize H (z i) (z j)) V / V := by
        apply div_nonneg _ hV.le
        apply le_min _ hV.le
        unfold relSize; positivity
      have hη : 2 * (la_ew H V a c t (z i) * la_ew H V a c t (z j))
          ≤ la_m1S H V a c t z A * (la_ew H V a c t (z i) + la_ew H V a c t (z j)) := by
        have h1 := mul_nonneg (sub_nonneg.2 (la_ew_le_m1 (H := H) (V := V) (a := a) (t := t) c z A hi)) (la_ew_nonneg H V a c t (z j))
        have h2 := mul_nonneg (sub_nonneg.2 (la_ew_le_m1 (H := H) (V := V) (a := a) (t := t) c z A hj)) (la_ew_nonneg H V a c t (z i))
        nlinarith
      have hA : 0 ≤ 4 * Λ * (min (relSize H (z i) (z j)) V / V) * la_F ζ q ε ((z i).1 - (z j).1) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hΛ) hm) hF
      have hB := mul_le_mul_of_nonneg_left hη hA
      nlinarith [hk, hB]
    · have hij' : i = j := not_not.mp hij
      subst hij'
      simp
  have hs := Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun j hj => hpw i hi j hj))
  simp only [Finset.sum_sub_distrib] at hs
  have e : ∑ i ∈ A, ∑ j ∈ A, (if i ≠ j then 4 * Λ * la_m1S H V a c t z A
        * ((min (relSize H (z i) (z j)) V / V) * (la_ew H V a c t (z i) + la_ew H V a c t (z j))
          * la_F ζ q ε ((z i).1 - (z j).1)) else 0) = 4 * Λ * la_m1S H V a c t z A
          * la_DS ζ q ε H V a c t z A := by
    unfold la_DS
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    split_ifs <;> ring
  unfold la_PdS
  linarith [hs, e]

lemma la_PdS_nonneg {ζ : ℝ → ℝ} {q ε H V a t : ℝ} (hq : 0 ≤ q) (c : Phase) (z : ι → Phase)
    (A : Finset ι) : 0 ≤ la_PdS ζ q ε H V a c t z A := by
  unfold la_PdS
  refine Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => ?_))
  split_ifs
  · exact mul_nonneg (mul_nonneg (la_cw_nonneg H V a c t _) (la_cw_nonneg H V a c t _))
      (la_F_nonneg hq _)
  · exact le_refl _

lemma la_DS_nonneg {ζ : ℝ → ℝ} {q ε H V a t : ℝ} (hq : 0 ≤ q) (hH : 0 < H) (hV : 0 < V)
    (c : Phase) (z : ι → Phase) (A : Finset ι) : 0 ≤ la_DS ζ q ε H V a c t z A := by
  unfold la_DS
  refine Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun l _ => ?_))
  split_ifs
  · have hm : 0 ≤ min (relSize H (z i) (z l)) V / V :=
      div_nonneg (le_min (relSize_nonneg hH _ _) hV.le) hV.le
    exact mul_nonneg (mul_nonneg hm (add_nonneg (la_ew_nonneg H V a c t _)
      (la_ew_nonneg H V a c t _))) (la_F_nonneg hq _)
  · exact le_refl _

lemma la_m1S_nonneg (H V a t : ℝ) (c : Phase) (z : ι → Phase) (A : Finset ι) :
    0 ≤ la_m1S H V a c t z A :=
  Finset.sum_nonneg (fun i _ => la_ew_nonneg H V a c t _)

lemma la_FS_nonneg (H V a t : ℝ) (c : Phase) (z : ι → Phase) (f : ι → Pos) (A : Finset ι) :
    0 ≤ la_FS H V a c t z f A :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (la_ew_nonneg H V a c t _) (norm_nonneg _))

/-- The one-time lower bound `LnS` (`la_sum`). -/
theorem la_sum {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {q ε H V a t Λ : ℝ} (c : Phase)
    (hq : 0 < q) (hε : 0 < ε) (hH : 0 < H) (hV : 0 < V) (hκ : |t - a| ≤ 3 * H)
    {A : Finset ι} {z : ι → Phase} {α f : ι → Pos}
    (hinj : ∀ i ∈ A, ∀ j ∈ A, (z i).1 = (z j).1 → i = j)
    (hα : ∀ i ∈ A, α i = ∑ l ∈ A, (if l ≠ i then la_F ζ q ε ((z i).1 - (z l).1)
        • (‖(z i).1 - (z l).1‖⁻¹ • ((z i).1 - (z l).1)) else 0) + f i)
    (hΛ : 1 ≤ Λ) (hg : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → la_g ε ‖(z i).1 - (z j).1‖ ≤ Λ)
    {W : Finset ι} {n₁ : ℕ}
    (hW : ∀ i ∈ A, i ∈ W → (A.filter (fun l => relSize H (z i) (z l) ≤ V)).card ≤ n₁)
    (hn : 10 ^ 9 * Λ ^ 2 * (q / ε) / V ^ 2 * (n₁ : ℝ) ≤ 1 / 4) :
    1 / 2 * la_KS H V a c t ε z A + 1 / 2 * la_PdS ζ q ε H V a c t z A
        + 1 / 2 * la_PrS ζ q ε H V a c t z A
      - 500 * Λ * la_m1S H V a c t z A
          * (la_DS ζ q ε H V a c t z A + la_FS H V a c t z f A)
      - 10 ^ 9 * Λ ^ 2 * (q / ε) / V ^ 2 * (A.card : ℝ) * la_TS H V a c t ε z W A
      ≤ la_GpS H V a c t ε z α A := by
  have hΛ0 : 0 ≤ Λ := by linarith
  have c3 := la_GpS_split ζ q ε H V a c t z α f A hα
  have d1 := d1_DT (H := H) (V := V) (a := a) (t := t) hε c z A hinj
  have d2 := d2_f (H := H) (V := V) (a := a) (t := t) (Λ := Λ) hε hH hV hκ hΛ0 c z f A hg
  have d3 := d3_pair (ζ := ζ) (H := H) (V := V) (a := a) (t := t) (Λ := Λ) hq.le hε hH hV hκ
    hΛ0 c z A hinj hg
  have d4 := d4_tri (ζ := ζ) (H := H) (V := V) (a := a) (t := t) (Λ := Λ) hq.le hε hH hV hκ
    hΛ0 c z A hg
  have d5 := d5_mix hζ hq hε hH hV hκ hΛ c z A W hinj hg hW hn
  have hPd := la_PdS_nonneg (ζ := ζ) (H := H) (V := V) (a := a) (t := t) (ε := ε) hq.le c z A
  have hPr := la_PrS_nonneg (ζ := ζ) (H := H) (V := V) (a := a) (t := t) (ε := ε) hq.le hε c z A
  have hK := la_KS_nonneg (H := H) (V := V) (a := a) (t := t) (ε := ε) hε c z A
  have hm1 := la_m1S_nonneg H V a t c z A
  have hDS := la_DS_nonneg (ζ := ζ) (H := H) (V := V) (a := a) (t := t) (ε := ε) hq.le hH hV c z A
  have hFS := la_FS_nonneg H V a t c z f A
  have hX1 : 0 ≤ Λ * la_m1S H V a c t z A * la_DS ζ q ε H V a c t z A :=
    mul_nonneg (mul_nonneg hΛ0 hm1) hDS
  have hX2 : 0 ≤ Λ * la_m1S H V a c t z A * la_FS H V a c t z f A :=
    mul_nonneg (mul_nonneg hΛ0 hm1) hFS
  have e1 : 500 * Λ * la_m1S H V a c t z A * (la_DS ζ q ε H V a c t z A + la_FS H V a c t z f A)
      = 500 * (Λ * la_m1S H V a c t z A * la_DS ζ q ε H V a c t z A)
        + 500 * (Λ * la_m1S H V a c t z A * la_FS H V a c t z f A) := by ring
  have e2 : 9 * Λ * la_m1S H V a c t z A * la_FS H V a c t z f A
      = 9 * (Λ * la_m1S H V a c t z A * la_FS H V a c t z f A) := by ring
  have e3 : 4 * Λ * la_m1S H V a c t z A * la_DS ζ q ε H V a c t z A
      = 4 * (Λ * la_m1S H V a c t z A * la_DS ζ q ε H V a c t z A) := by ring
  have e4 : 400 * Λ * la_m1S H V a c t z A * la_DS ζ q ε H V a c t z A
      = 400 * (Λ * la_m1S H V a c t z A * la_DS ζ q ε H V a c t z A) := by ring
  linarith [c3, d1, d2, d3, d4, d5, hPd, hPr, hK, hX1, hX2, e1, e2, e3, e4]

end ChaosF.Proofs
