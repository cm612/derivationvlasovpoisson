module

public import ChaosF.Section3.Proofs.LnE1

/-! # Part F, Section 3: pointwise budget bounds of `LineAction` (prefix `e_`, file LnE1b)

Pointwise bounds at one time `t` for the weights `η_i = χ_{1/2}` of the labels of `A`: far labels have `η ≤ exp(-50 L²)`,
the pair sum `𝒟`, the exterior sum `Σ η_i‖f_i‖` and the count `Σ η_i`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse Real MeasureTheory Set Filter Topology

variable {N : ℕ}

lemma e_profile_le {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {r : ℝ} (hr : 0 < r) : |coreProfile ζ r| ≤ 3 := by
  obtain ⟨hs0, hs1⟩ := hζ.mem_Icc r hr.le
  have hσ : (0 : ℝ) ≤ 1 - sigmaStar := by unfold sigmaStar eta; norm_num
  have hp0 : 0 ≤ r ^ (1 - sigmaStar) := Real.rpow_nonneg hr.le _
  have hq : r ^ (-2 : ℝ) = (r ^ 2)⁻¹ := by rw [Real.rpow_neg hr.le, Real.rpow_two]
  have hq0 : 0 ≤ (r ^ 2)⁻¹ := by positivity
  unfold coreProfile
  rw [hq]
  rcases le_total r 1 with h1 | h1
  · have hp1 : r ^ (1 - sigmaStar) ≤ 1 := Real.rpow_le_one hr.le h1 hσ
    rcases le_total r (3 / 4) with h2 | h2
    · rw [hζ.one_of_le r hr.le h2]
      rw [abs_le]; constructor <;> nlinarith
    · have hr2 : 9 / 16 ≤ r ^ 2 := by nlinarith
      have hinv : (r ^ 2)⁻¹ ≤ 16 / 9 := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
      rw [abs_le]; constructor <;> nlinarith
  · rw [hζ.zero_of_ge r h1]
    have hr2 : 1 ≤ r ^ 2 := by nlinarith
    have hinv : (r ^ 2)⁻¹ ≤ 1 := by rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
    rw [abs_le]; constructor <;> nlinarith

lemma e_coreForce_norm_of_ne {ζ : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) {x : Pos} (hx : x ≠ 0) :
    ‖coreForce ζ ε x‖ = |ε ^ (-2 : ℝ) * coreProfile ζ (‖x‖ / ε)| := by
  have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
  unfold coreForce
  rw [if_neg hx, norm_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx'.ne', mul_one,
    Real.norm_eq_abs]

lemma e_coreForce_le {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) (x : Pos) :
    ‖coreForce ζ ε x‖ ≤ 3 / ε ^ 2 := by
  by_cases hx : x = 0
  · subst hx; unfold coreForce; simp; positivity
  · rw [e_coreForce_norm_of_ne hε hx]
    have hr : 0 < ‖x‖ / ε := div_pos (norm_pos_iff.mpr hx) hε
    have hpow : ε ^ (-2 : ℝ) = 1 / ε ^ 2 := by rw [Real.rpow_neg hε.le, Real.rpow_two, one_div]
    rw [hpow, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / ε ^ 2)]
    calc 1 / ε ^ 2 * |coreProfile ζ (‖x‖ / ε)| ≤ 1 / ε ^ 2 * 3 :=
          mul_le_mul_of_nonneg_left (e_profile_le hζ hr) (by positivity)
      _ = 3 / ε ^ 2 := by ring

lemma e_coreForce_neg {ζ : ℝ → ℝ} {ε : ℝ} (x : Pos) : coreForce ζ ε (-x) = -coreForce ζ ε x := by
  by_cases hx : x = 0
  · subst hx; simp [coreForce]
  · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
    unfold coreForce
    rw [if_neg hnx, if_neg hx]
    simp only [smul_neg, norm_neg]

lemma e_pairF_symm {ζ : ℝ → ℝ} {ε : ℝ} (Z : Config N) (i j : Fin N) :
    pairF ζ ε Z j i = pairF ζ ε Z i j := by
  unfold pairF
  congr 1
  have h : (Z j).1 - (Z i).1 = -((Z i).1 - (Z j).1) := by abel
  rw [h, e_coreForce_neg, norm_neg]

lemma e_relSize_symm (H : ℝ) (z z' : Phase) : relSize H z z' = relSize H z' z := by
  unfold relSize
  rw [norm_sub_rev z.2, norm_sub_rev z.1]

lemma e_pairF_le {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) (Z : Config N) (i j : Fin N) :
    0 ≤ pairF ζ ε Z i j ∧ pairF ζ ε Z i j ≤ 3 * charge N / ε ^ 2 := by
  have hc : 0 ≤ charge N := by unfold RepulsiveChaos.charge; positivity
  unfold pairF
  refine ⟨mul_nonneg hc (norm_nonneg _), ?_⟩
  calc charge N * ‖coreForce ζ ε ((Z i).1 - (Z j).1)‖ ≤ charge N * (3 / ε ^ 2) :=
        mul_le_mul_of_nonneg_left (e_coreForce_le hζ hε _) hc
    _ = 3 * charge N / ε ^ 2 := by ring

lemma e_split (A : Finset (Fin N)) (X : Fin N → Fin N → ℝ) :
    ∑ i ∈ A, ∑ j ∈ A.erase i, X i j = ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j), (X i j + X j i) := by
  have h1 : ∀ i ∈ A, ∑ j ∈ A.erase i, X i j = ∑ j ∈ A, (if i < j then X i j else 0)
      + ∑ j ∈ A, (if j < i then X i j else 0) := by
    intro i hi
    rw [← Finset.sum_add_distrib, ← Finset.sum_erase_add A _ hi]
    have hfi : (if i < i then X i i else 0) + (if i < i then X i i else 0) = 0 := by simp
    rw [hfi, add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    rcases lt_trichotomy i j with h | h | h
    · rw [if_pos h, if_neg (lt_asymm h), add_zero]
    · exact absurd h.symm hji
    · rw [if_neg (lt_asymm h), if_pos h, zero_add]
  have key : ∀ i, ∑ j ∈ A.filter (fun j => i < j), (X i j + X j i)
      = ∑ j ∈ A, (if i < j then X i j else 0) + ∑ j ∈ A, (if i < j then X j i else 0) := by
    intro i
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun i hi => h1 i hi), Finset.sum_congr rfl (fun i _ => key i),
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_comm

lemma e_chi_half_le_one (H V a : ℝ) (c : Phase) (t : ℝ) (z : Phase) :
    la_chi (1 / 2) H V a c t z ≤ 1 := by
  unfold la_chi
  apply Real.exp_le_one_iff.mpr
  have := la_Sig_ge_one H V a c t z
  nlinarith

lemma e_far (H V a : ℝ) (c : Phase) (A : Finset (Fin N)) (γ : ℝ → Config N) (t : ℝ) {i : Fin N}
    (hV : 0 < V) (hi : i ∈ A) (hnr : i ∉ near A H a t (bigRadius N V) c (γ t)) :
    la_chi (1 / 2) H V a c t (γ t i) ≤ Real.exp (-50 * logScale N ^ 2) := by
  have hfar : (100 * logScale N ^ 2) * V < ‖mark H a t (γ t i) - c‖ := by
    by_contra hcon
    push_neg at hcon
    exact hnr (Finset.mem_filter.2 ⟨hi, by unfold bigRadius; linarith⟩)
  have hS := la_sig_of_far H V a c t (γ t i) (100 * logScale N ^ 2) hV hfar
  unfold la_chi
  apply Real.exp_le_exp.mpr
  linarith

lemma e_sum_ite_mem {A nr : Finset (Fin N)} (hsub : nr ⊆ A) (g : Fin N → ℝ) :
    ∑ i ∈ A, (if i ∈ nr then g i else 0) = ∑ i ∈ nr, g i := by
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩

lemma e_pair_bound {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε H V a : ℝ} (hε : 0 < ε) (hH : 0 < H) (hV : 0 < V)
    (c : Phase) (A : Finset (Fin N)) (t : ℝ) (γ : ℝ → Config N) {i j : Fin N} (hi : i ∈ A) (hj : j ∈ A) :
    (min (relSize H (γ t i) (γ t j)) V / V) * (la_chi (1 / 2) H V a c t (γ t i) + la_chi (1 / 2) H V a c t (γ t j))
        * pairF ζ ε (γ t) i j
    + (min (relSize H (γ t j) (γ t i)) V / V) * (la_chi (1 / 2) H V a c t (γ t j) + la_chi (1 / 2) H V a c t (γ t i))
        * pairF ζ ε (γ t) j i
    ≤ 4 * V * (if i ∈ near A H a t (bigRadius N V) c (γ t) ∨ j ∈ near A H a t (bigRadius N V) c (γ t) then
        pairF ζ ε (γ t) i j * min (relSize H (γ t i) (γ t j)) V / V ^ 2 else 0)
      + 12 * (charge N / ε ^ 2) * Real.exp (-50 * logScale N ^ 2) := by
  have hc : 0 ≤ charge N := by unfold RepulsiveChaos.charge; positivity
  have hr : 0 ≤ relSize H (γ t i) (γ t j) := by unfold relSize; positivity
  rw [e_relSize_symm H (γ t j), e_pairF_symm (ζ := ζ) (ε := ε) (γ t) i j]
  have hm0 : 0 ≤ min (relSize H (γ t i) (γ t j)) V / V := div_nonneg (le_min hr hV.le) hV.le
  have hmV : min (relSize H (γ t i) (γ t j)) V / V ≤ 1 := (div_le_one hV).2 (min_le_right _ _)
  obtain ⟨hp0, hp1⟩ := e_pairF_le hζ hε (γ t) i j
  have hηi0 := la_chi_nonneg (1 / 2) H V a c t (γ t i)
  have hηj0 := la_chi_nonneg (1 / 2) H V a c t (γ t j)
  have hηi1 := e_chi_half_le_one H V a c t (γ t i)
  have hηj1 := e_chi_half_le_one H V a c t (γ t j)
  have he0 : 0 ≤ Real.exp (-50 * logScale N ^ 2) := (Real.exp_pos _).le
  have hcε : 0 ≤ charge N / ε ^ 2 := div_nonneg hc (sq_nonneg ε)
  have hc12 : 0 ≤ 12 * (charge N / ε ^ 2) * Real.exp (-50 * logScale N ^ 2) :=
    mul_nonneg (mul_nonneg (by norm_num) hcε) he0
  have hVne : V ≠ 0 := hV.ne'
  set q := min (relSize H (γ t i) (γ t j)) V / V with hq
  set p := pairF ζ ε (γ t) i j with hp
  set m := min (relSize H (γ t i) (γ t j)) V with hm
  set ηi := la_chi (1 / 2) H V a c t (γ t i) with hηi
  set ηj := la_chi (1 / 2) H V a c t (γ t j) with hηj
  set e := Real.exp (-50 * logScale N ^ 2) with he
  have heq : q * (ηi + ηj) * p + q * (ηj + ηi) * p = 2 * (q * p * (ηi + ηj)) := by ring
  have hqp : 0 ≤ q * p := mul_nonneg hm0 hp0
  by_cases hP : i ∈ near A H a t (bigRadius N V) c (γ t) ∨ j ∈ near A H a t (bigRadius N V) c (γ t)
  · rw [if_pos hP]
    have hm' : 4 * V * (p * m / V ^ 2) = 4 * (q * p) := by
      rw [hq, hm]; field_simp
    have hs : ηi + ηj ≤ 2 := by linarith
    have key : q * p * (ηi + ηj) ≤ q * p * 2 := mul_le_mul_of_nonneg_left hs hqp
    rw [heq, hm']
    linarith
  · rw [if_neg hP]
    push_neg at hP
    have hfi := e_far H V a c A γ t hV hi hP.1
    have hfj := e_far H V a c A γ t hV hj hP.2
    have hA : q * p ≤ 1 * (3 * charge N / ε ^ 2) := mul_le_mul hmV hp1 hp0 zero_le_one
    have hB : ηi + ηj ≤ 2 * e := by linarith
    have hK : 0 ≤ 1 * (3 * charge N / ε ^ 2) :=
      mul_nonneg zero_le_one (div_nonneg (mul_nonneg (by norm_num) hc) (sq_nonneg ε))
    have hC : q * p * (ηi + ηj) ≤ (1 * (3 * charge N / ε ^ 2)) * (2 * e) :=
      mul_le_mul hA hB (by linarith) hK
    have hR : 4 * V * 0 + 12 * (charge N / ε ^ 2) * e = 2 * ((1 * (3 * charge N / ε ^ 2)) * (2 * e)) := by
      ring
    rw [heq, hR]
    linarith

lemma e_Dpt {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε H V a : ℝ} (hε : 0 < ε) (hH : 0 < H) (hV : 0 < V)
    (c : Phase) (A : Finset (Fin N)) (t : ℝ) (γ : ℝ → Config N) :
    ∑ i ∈ A, ∑ j ∈ A.erase i,
      (min (relSize H (γ t i) (γ t j)) V / V) * (la_chi (1 / 2) H V a c t (γ t i) + la_chi (1 / 2) H V a c t (γ t j))
        * pairF ζ ε (γ t) i j
    ≤ 4 * V * (∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧
          (i ∈ near A H a t (bigRadius N V) c (γ t) ∨ j ∈ near A H a t (bigRadius N V) c (γ t))),
        pairF ζ ε (γ t) i j * min (relSize H (γ t i) (γ t j)) V / V ^ 2)
      + 32 * (N : ℝ) ^ 2 * (charge N / ε ^ 2) * Real.exp (-50 * logScale N ^ 2) := by
  have hc : 0 ≤ charge N := by unfold RepulsiveChaos.charge; positivity
  have hcε : 0 ≤ charge N / ε ^ 2 := div_nonneg hc (sq_nonneg ε)
  have he0 : 0 ≤ Real.exp (-50 * logScale N ^ 2) := (Real.exp_pos _).le
  set X : Fin N → Fin N → ℝ := fun i j => (min (relSize H (γ t i) (γ t j)) V / V)
    * (la_chi (1 / 2) H V a c t (γ t i) + la_chi (1 / 2) H V a c t (γ t j)) * pairF ζ ε (γ t) i j with hX
  have hs := e_split A X
  rw [show (∑ i ∈ A, ∑ j ∈ A.erase i,
      (min (relSize H (γ t i) (γ t j)) V / V) * (la_chi (1 / 2) H V a c t (γ t i) + la_chi (1 / 2) H V a c t (γ t j))
        * pairF ζ ε (γ t) i j) = ∑ i ∈ A, ∑ j ∈ A.erase i, X i j from rfl, hs]
  have hpt : ∀ i ∈ A, ∀ j ∈ A.filter (fun j => i < j),
      X i j + X j i ≤ 4 * V * (if i ∈ near A H a t (bigRadius N V) c (γ t) ∨
          j ∈ near A H a t (bigRadius N V) c (γ t) then
          pairF ζ ε (γ t) i j * min (relSize H (γ t i) (γ t j)) V / V ^ 2 else 0)
        + 12 * (charge N / ε ^ 2) * Real.exp (-50 * logScale N ^ 2) := by
    intro i hi j hj
    rw [Finset.mem_filter] at hj
    exact e_pair_bound hζ hε hH hV c A t γ hi hj.1
  have hT : ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j),
      (12 * (charge N / ε ^ 2) * Real.exp (-50 * logScale N ^ 2)) ≤
      32 * (N : ℝ) ^ 2 * (charge N / ε ^ 2) * Real.exp (-50 * logScale N ^ 2) := by
    have hcard : (A.card : ℝ) ≤ N := by
      have := Finset.card_le_univ A
      simp only [Fintype.card_fin] at this
      exact_mod_cast this
    have hc12 : 0 ≤ 12 * (charge N / ε ^ 2) * Real.exp (-50 * logScale N ^ 2) :=
      mul_nonneg (mul_nonneg (by norm_num) hcε) he0
    calc ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j),
          (12 * (charge N / ε ^ 2) * Real.exp (-50 * logScale N ^ 2))
        ≤ ∑ i ∈ A, ∑ j ∈ A, (12 * (charge N / ε ^ 2) * Real.exp (-50 * logScale N ^ 2)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => hc12)
      _ = (A.card : ℝ) * (A.card : ℝ) * (12 * (charge N / ε ^ 2) * Real.exp (-50 * logScale N ^ 2)) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ (N : ℝ) * (N : ℝ) * (12 * (charge N / ε ^ 2) * Real.exp (-50 * logScale N ^ 2)) := by
          have h0 : (0 : ℝ) ≤ A.card := by positivity
          gcongr
      _ ≤ 32 * (N : ℝ) ^ 2 * (charge N / ε ^ 2) * Real.exp (-50 * logScale N ^ 2) := by
          have hX : 0 ≤ (charge N / ε ^ 2) * Real.exp (-50 * logScale N ^ 2) := mul_nonneg hcε he0
          nlinarith [hX, sq_nonneg (N : ℝ)]
  have hS : ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧
          (i ∈ near A H a t (bigRadius N V) c (γ t) ∨ j ∈ near A H a t (bigRadius N V) c (γ t))),
        pairF ζ ε (γ t) i j * min (relSize H (γ t i) (γ t j)) V / V ^ 2
      = ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j),
        (if i ∈ near A H a t (bigRadius N V) c (γ t) ∨ j ∈ near A H a t (bigRadius N V) c (γ t) then
          pairF ζ ε (γ t) i j * min (relSize H (γ t i) (γ t j)) V / V ^ 2 else 0) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i < j <;> by_cases h' : (i ∈ near A H a t (bigRadius N V) c (γ t) ∨
      j ∈ near A H a t (bigRadius N V) c (γ t)) <;> simp [h, h']
  calc ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j), (X i j + X j i)
      ≤ ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j), (4 * V * (if i ∈ near A H a t (bigRadius N V) c (γ t) ∨
          j ∈ near A H a t (bigRadius N V) c (γ t) then
          pairF ζ ε (γ t) i j * min (relSize H (γ t i) (γ t j)) V / V ^ 2 else 0)
        + 12 * (charge N / ε ^ 2) * Real.exp (-50 * logScale N ^ 2)) :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hpt i hi j hj
    _ = 4 * V * (∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j), (if i ∈ near A H a t (bigRadius N V) c (γ t) ∨
          j ∈ near A H a t (bigRadius N V) c (γ t) then
          pairF ζ ε (γ t) i j * min (relSize H (γ t i) (γ t j)) V / V ^ 2 else 0))
        + ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j),
          (12 * (charge N / ε ^ 2) * Real.exp (-50 * logScale N ^ 2)) := by
        simp only [Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ _ := by rw [← hS]; linarith [hT]

lemma e_Fpt {H V a : ℝ} (hV : 0 < V) (c : Phase) (A : Finset (Fin N)) (t : ℝ) (γ : ℝ → Config N)
    (f : ℝ → Fin N → Pos) :
    ∑ i ∈ A, la_chi (1 / 2) H V a c t (γ t i) * ‖f t i‖
      ≤ V * (∑ i ∈ near A H a t (bigRadius N V) c (γ t), ‖f t i‖ / V)
        + Real.exp (-50 * logScale N ^ 2) * ∑ i ∈ A, ‖f t i‖ := by
  have hsub : near A H a t (bigRadius N V) c (γ t) ⊆ A := Finset.filter_subset _ _
  have he0 : 0 ≤ Real.exp (-50 * logScale N ^ 2) := (Real.exp_pos _).le
  have hpt : ∀ i ∈ A, la_chi (1 / 2) H V a c t (γ t i) * ‖f t i‖
      ≤ (if i ∈ near A H a t (bigRadius N V) c (γ t) then ‖f t i‖ else 0)
        + Real.exp (-50 * logScale N ^ 2) * ‖f t i‖ := by
    intro i hi
    have hn := norm_nonneg (f t i)
    by_cases h : i ∈ near A H a t (bigRadius N V) c (γ t)
    · rw [if_pos h]
      have := e_chi_half_le_one H V a c t (γ t i)
      nlinarith
    · rw [if_neg h, zero_add]
      exact mul_le_mul_of_nonneg_right (e_far H V a c A γ t hV hi h) hn
  have hV' : V * (∑ i ∈ near A H a t (bigRadius N V) c (γ t), ‖f t i‖ / V)
      = ∑ i ∈ near A H a t (bigRadius N V) c (γ t), ‖f t i‖ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  calc ∑ i ∈ A, la_chi (1 / 2) H V a c t (γ t i) * ‖f t i‖
      ≤ ∑ i ∈ A, ((if i ∈ near A H a t (bigRadius N V) c (γ t) then ‖f t i‖ else 0)
          + Real.exp (-50 * logScale N ^ 2) * ‖f t i‖) := Finset.sum_le_sum hpt
    _ = ∑ i ∈ near A H a t (bigRadius N V) c (γ t), ‖f t i‖
          + Real.exp (-50 * logScale N ^ 2) * ∑ i ∈ A, ‖f t i‖ := by
        rw [Finset.sum_add_distrib, e_sum_ite_mem hsub, Finset.mul_sum]
    _ = _ := by rw [hV']

lemma e_m0 {H V a : ℝ} (hV : 0 < V) (c : Phase) (A : Finset (Fin N)) (t : ℝ) (γ : ℝ → Config N) :
    ∑ i ∈ A, la_chi (1 / 2) H V a c t (γ t i)
      ≤ ((near A H a t (bigRadius N V) c (γ t)).card : ℝ) + N * Real.exp (-50 * logScale N ^ 2) := by
  have hsub : near A H a t (bigRadius N V) c (γ t) ⊆ A := Finset.filter_subset _ _
  have hpt : ∀ i ∈ A, la_chi (1 / 2) H V a c t (γ t i)
      ≤ (if i ∈ near A H a t (bigRadius N V) c (γ t) then (1 : ℝ) else 0)
        + Real.exp (-50 * logScale N ^ 2) := by
    intro i hi
    have he0 : 0 ≤ Real.exp (-50 * logScale N ^ 2) := (Real.exp_pos _).le
    by_cases h : i ∈ near A H a t (bigRadius N V) c (γ t)
    · rw [if_pos h]
      have := e_chi_half_le_one H V a c t (γ t i)
      linarith
    · rw [if_neg h, zero_add]
      exact e_far H V a c A γ t hV hi h
  have hcard : (A.card : ℝ) ≤ N := by
    have := Finset.card_le_univ A
    simp only [Fintype.card_fin] at this
    exact_mod_cast this
  have he0 : 0 ≤ Real.exp (-50 * logScale N ^ 2) := (Real.exp_pos _).le
  calc ∑ i ∈ A, la_chi (1 / 2) H V a c t (γ t i)
      ≤ ∑ i ∈ A, ((if i ∈ near A H a t (bigRadius N V) c (γ t) then (1 : ℝ) else 0)
          + Real.exp (-50 * logScale N ^ 2)) := Finset.sum_le_sum hpt
    _ = ((near A H a t (bigRadius N V) c (γ t)).card : ℝ)
          + A.card * Real.exp (-50 * logScale N ^ 2) := by
        rw [Finset.sum_add_distrib, e_sum_ite_mem hsub]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ _ := by
        have : (A.card : ℝ) * Real.exp (-50 * logScale N ^ 2) ≤ N * Real.exp (-50 * logScale N ^ 2) :=
          mul_le_mul_of_nonneg_right hcard he0
        linarith

end ChaosF.Proofs
