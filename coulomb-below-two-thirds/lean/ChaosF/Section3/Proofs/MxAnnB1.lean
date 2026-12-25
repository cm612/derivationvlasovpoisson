module

public import ChaosF.Section3.Proofs.MxAnnD
public import ChaosF.Section3.Proofs.MxLineD
public import ChaosF.Section3.Proofs.MxLineE
public import ChaosF.Section3.Proofs.MxBalC
public import ChaosF.Section3.Proofs.MxPermC1
public import ChaosF.Section3.Proofs.CpTime
public import ChaosF.Section3.Proofs.MxPermS

/-! # Part F, Section 3: the internal forces against the line test, one particle pair (FILE MxAnnB1, prefix `mxob_`)

* `mxob_scale`: the relations of `ℓ = h₀ / B'` with `l0 = h₀ / bb`;
* `mxob_src`: the reference paths of the sources form a family `mx_Src` without jumps;
* `mxob_Hg`, `mxob_DHg`, `mxob_spatial`: the pointwise bounds, with the count of the sources along a line. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- The support indicator of the line profile. -/
noncomputable def mxob_ind (U B' hh : ℝ) (x v : Pos) : ℝ :=
  if U / 4 ≤ ‖v‖ ∧ ‖v‖ ≤ 4 * U ∧ ‖mx_p x v‖ ≤ 100 * B' ∧
    -2 * hh ≤ mx_sig x v ∧ mx_sig x v ≤ 60 * B' then 1 else 0

lemma mxob_ind_nonneg (U B' hh : ℝ) (x v : Pos) : 0 ≤ mxob_ind U B' hh x v := by
  unfold mxob_ind; split_ifs <;> norm_num

/-- The relations between `ℓ = hh / B'`, `B' = 2 w`, and `l0 = hh / bb` when `2000 w < hh`. -/
lemma mxob_scale {U hh bb A0 w : ℝ} (hU : 0 < U) (hhh : 0 < hh) (hbb : 0 < bb) (hA : 0 ≤ A0)
    (hw : w = min hh (A0 + bb / min 1 (U ^ (3 / 2 : ℝ)))) (h2000 : 2000 * w < hh) :
    0 < 2 * w ∧ 1000 * (2 * w) ≤ hh ∧ 1 ≤ hh / (2 * w) ∧
      (hh / (2 * w)) ^ 2 / U ^ 2 ≤ (hh / bb) ^ 2 ∧
      (hh / (2 * w)) ^ 2 / U ^ 3 ≤ (hh / bb) ^ 2 ∧
      (hh / (2 * w)) ^ 3 / U ^ 4 ≤ (hh / bb) ^ 3 ∧
      (hh / (2 * w)) ^ 3 / U ^ 4 ≤ (hh / bb) ^ 3 * U ^ (1 / 2 : ℝ) := by
  set m : ℝ := min 1 (U ^ (3 / 2 : ℝ)) with hm
  have hUp : 0 < U ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hU _
  have hm0 : 0 < m := lt_min one_pos hUp
  have hbm : 0 < bb / m := div_pos hbb hm0
  have hwge : bb / m ≤ w := by
    have hlt : w < hh := by
      have : 0 ≤ w := by rw [hw]; exact le_min hhh.le (add_nonneg hA hbm.le)
      linarith
    have : w = A0 + bb / m := by
      rcases min_choice hh (A0 + bb / m) with h | h
      · rw [h] at hw; linarith
      · rw [hw, h]
    linarith
  have hw0 : 0 < w := lt_of_lt_of_le hbm hwge
  have hℓ1 : 1 ≤ hh / (2 * w) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hℓ0 : 0 ≤ hh / (2 * w) := zero_le_one.trans hℓ1
  have hl0 : 0 ≤ hh / bb := (div_pos hhh hbb).le
  have hℓm : hh / (2 * w) ≤ hh / bb * m := by
    have h1 : bb ≤ w * m := (div_le_iff₀ hm0).1 hwge
    rw [div_le_iff₀ (by positivity)]
    have h2 : hh / bb * m * (2 * w) = hh * (2 * (w * m)) / bb := by ring
    rw [h2, le_div_iff₀ hbb]
    exact mul_le_mul_of_nonneg_left (by linarith) hhh.le
  -- powers of `m` against powers of `U`
  have hmU : m ≤ U ^ (3 / 2 : ℝ) := min_le_right _ _
  have hm1 : m ≤ 1 := min_le_left _ _
  have e32 : (U ^ (3 / 2 : ℝ)) ^ 2 = U ^ 3 := by
    rw [← Real.rpow_natCast (U ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hU.le, ← Real.rpow_natCast U 3]
    norm_num
  have h2a : m ^ 2 ≤ U ^ 3 := by
    rw [← e32]; exact pow_le_pow_left₀ hm0.le hmU 2
  have h2b : m ^ 2 ≤ U ^ 2 := by
    rcases le_total U 1 with h | h
    · exact h2a.trans (pow_le_pow_of_le_one hU.le h (by norm_num))
    · exact (pow_le_one₀ hm0.le hm1).trans (one_le_pow₀ h)
  have h3b : m ^ 3 ≤ U ^ 4 * U ^ (1 / 2 : ℝ) := by
    have e : U ^ 4 * U ^ (1 / 2 : ℝ) = U ^ (9 / 2 : ℝ) := by
      rw [← Real.rpow_natCast U 4, ← Real.rpow_add hU]; norm_num
    have e3 : (U ^ (3 / 2 : ℝ)) ^ 3 = U ^ (9 / 2 : ℝ) := by
      rw [← Real.rpow_natCast (U ^ (3 / 2 : ℝ)) 3, ← Real.rpow_mul hU.le]; norm_num
    rw [e, ← e3]; exact pow_le_pow_left₀ hm0.le hmU 3
  have h3a : m ^ 3 ≤ U ^ 4 := by
    rcases le_total U 1 with h | h
    · refine h3b.trans (mul_le_of_le_one_right (by positivity) ?_)
      exact Real.rpow_le_one hU.le h (by norm_num)
    · exact (pow_le_one₀ hm0.le hm1).trans (one_le_pow₀ h)
  have key : ∀ (n : ℕ) (Q : ℝ), 0 < Q → m ^ n ≤ Q → (hh / (2 * w)) ^ n / Q ≤ (hh / bb) ^ n := by
    intro n Q hQ h
    rw [div_le_iff₀ hQ]
    refine (pow_le_pow_left₀ hℓ0 hℓm n).trans ?_
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left h (pow_nonneg hl0 n)
  refine ⟨by positivity, by linarith, hℓ1, key 2 _ (by positivity) h2b, key 2 _ (by positivity) h2a,
    key 3 _ (by positivity) h3a, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  refine (pow_le_pow_left₀ hℓ0 hℓm 3).trans ?_
  rw [mul_pow, mul_assoc, mul_comm (U ^ (1 / 2 : ℝ))]
  exact mul_le_mul_of_nonneg_left h3b (pow_nonneg hl0 3)

/-! ### The sources -/

/-- The reference paths of the sources are a family without jumps. -/
lemma mxob_src {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f) (D : Block N)
    (hD : D.Physical T pad f) (hpad : D.tf < pad) (t : ℝ) (ht : t ≤ D.tf) (S : Finset (Fin N)) :
    mx_Src t S ∅ (fun j u => (D.bar (max u 0) j).1) (fun j u => (D.bar (max u 0) j).2)
      (fun j u => (D.bar u j).2) (fun j u => E f (D.t₀ + u) (D.bar u j).1) := by
  have hI : ∀ a b : ℝ, 0 ≤ a → b ≤ t → Icc a b ⊆ Icc 0 D.tf := fun a b ha hb =>
    Icc_subset_Icc ha (hb.trans ht)
  have piece : ∀ (j : Fin N) (a b : ℝ), 0 ≤ a → a < b → b ≤ t →
      ContDiffOn ℝ 1 (fun u => (D.bar (max u 0) j).1) (Icc a b) ∧
      ContDiffOn ℝ 1 (fun u => (D.bar (max u 0) j).2) (Icc a b) := by
    intro j a b ha hab hb
    have hE := (cp_cap_E_path hf hD.range.1 hpad hD.start (mxi_bar1_c D hD hpad j)).mono (hI a b ha hb)
    have h2 : ContDiffOn ℝ 1 (fun u => (D.bar u j).2) (Icc a b) :=
      cp_cap_contDiffOn_of_deriv hab (fun u hu => (mx_bar_snd_hasDeriv D hD hpad j
        (hI a b ha hb hu)).hasDerivWithinAt) hE
    have h1 : ContDiffOn ℝ 1 (fun u => (D.bar u j).1) (Icc a b) :=
      cp_cap_contDiffOn_of_deriv hab (fun u hu => (mx_bar_hasDeriv D hD hpad j
        (hI a b ha hb hu)).hasDerivWithinAt) h2.continuousOn
    refine ⟨h1.congr (fun u hu => ?_), h2.congr (fun u hu => ?_)⟩ <;>
      simp only [max_eq_left (ha.trans hu.1)]
  refine ⟨fun t' ht' => absurd ht' (Finset.notMem_empty t'), ?_, fun j _ a b ha hab hb _ => piece j a b ha hab hb, ?_⟩
  · intro j _
    refine ⟨?_, ?_⟩
    · have h : ContinuousOn (fun u => (D.bar u j).1) (Icc 0 t) := fun u hu =>
        (mx_bar_hasDeriv D hD hpad j (hI 0 t le_rfl le_rfl hu)).continuousAt.continuousWithinAt
      exact h.congr (fun u hu => by simp only [max_eq_left hu.1])
    · exact (mxi_Vc D hD hpad j).mono (hI 0 t le_rfl le_rfl)
  · intro j _ u hu _
    have hu' : u ∈ Icc 0 D.tf := ⟨hu.1.le, hu.2.le.trans ht⟩
    constructor
    · refine (mx_bar_hasDeriv D hD hpad j hu').congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hu.1] with v hv
      rw [max_eq_left (le_of_lt hv)]
    · refine (mx_bar_snd_hasDeriv D hD hpad j hu').congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hu.1] with v hv
      rw [max_eq_left (le_of_lt hv)]

/-! ### Norms of the derivatives of one source -/

/-- The norm of the second derivative is the norm of the iterated derivative. -/
lemma mxob_norm_fderiv2 {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H]
    [NormedSpace ℝ H] (g : G → H) (v : G) :
    ‖fderiv ℝ (fun w => fderiv ℝ g w) v‖ = ‖iteratedFDeriv ℝ 2 g v‖ := by
  rw [← norm_iteratedFDeriv_one (𝕜 := ℝ) (fun w => fderiv ℝ g w), norm_iteratedFDeriv_fderiv]

/-- A bound of a bilinear-valued derivative through its evaluations. -/
lemma mxob_opNorm_fderiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {Φ : E → F →L[ℝ] F →L[ℝ] ℝ} {y h : E} (hΦ : DifferentiableAt ℝ Φ y) {C : ℝ}
    (hC : 0 ≤ C) (H : ∀ a b : F, |fderiv ℝ (fun x => Φ x a b) y h| ≤ C * ‖a‖ * ‖b‖) :
    ‖fderiv ℝ Φ y h‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ hC fun a b => ?_
  have h1 := hΦ.hasFDerivAt.clm_apply (hasFDerivAt_const a y)
  have h2 := h1.clm_apply (hasFDerivAt_const b y)
  have e : fderiv ℝ Φ y h a b = fderiv ℝ (fun x => Φ x a b) y h := by
    rw [h2.fderiv]; simp
  rw [Real.norm_eq_abs, e]
  exact H a b

/-- The same for the third derivative of a function on `Pos`, applied to a vector. -/
lemma mxob_norm_fderiv3 (g : Pos → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (v w : Pos) :
    ‖fderiv ℝ (fun w' => fderiv ℝ (fun w => fderiv ℝ g w) w') v w‖ ≤ ‖iteratedFDeriv ℝ 3 g v‖ * ‖w‖ := by
  have hd : Differentiable ℝ (fun w' => fderiv ℝ (fun w => fderiv ℝ g w) w') :=
    ((hg.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)
  refine mxob_opNorm_fderiv (hd v) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun a b => ?_
  have e : (fun x => fderiv ℝ (fun w => fderiv ℝ g w) x a b) =
      fun x => iteratedFDeriv ℝ 2 g x ![a, b] := by
    funext x
    rw [iteratedFDeriv_two_apply]
    rfl
  rw [e]
  have hd2 : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 g) v :=
    (hg.differentiable_iteratedFDeriv (m := 2) (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top 2))) v
  have h := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Pos) ℝ ![a, b]).hasFDerivAt.comp v hd2.hasFDerivAt
  have e2 : (fun x => iteratedFDeriv ℝ 2 g x ![a, b]) =
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Pos) ℝ ![a, b]) ∘ iteratedFDeriv ℝ 2 g := rfl
  rw [e2, h.fderiv, ← Real.norm_eq_abs]
  refine (ContinuousMultilinearMap.le_opNorm (fderiv ℝ (iteratedFDeriv ℝ 2 g) v w) ![a, b]).trans ?_
  rw [Fin.prod_univ_two, mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  refine (ContinuousLinearMap.le_opNorm _ w).trans (le_of_eq ?_)
  rw [norm_fderiv_iteratedFDeriv]

/-- The line profile as a function on the phase space. -/
noncomputable def mxob_k (U hh B' s2 : ℝ) : Phase → ℝ := fun z => mx_ga U hh B' s2 z.1 z.2

lemma mxob_k_cd (U hh B' s2 : ℝ) (hU : 0 < U) : ContDiff ℝ (⊤ : ℕ∞) (mxob_k U hh B' s2) :=
  mx_ga_contDiff U hh B' s2 hU

/-- The constants of the four bounds of the line profile. -/
def mxob_Bounds (C2 C3 Cb Cx : ℝ) : Prop :=
  ∀ (U hh B' s2 : ℝ), 0 < U → 0 < B' → 1000 * B' ≤ hh → 0 ≤ s2 →
    (∀ x v : Pos, ‖mx_kH (mxob_k U hh B' s2) x v‖ ≤
      C2 * (s2 / U) * ((hh / B') / U) ^ 2 * mxob_ind U B' hh x v) ∧
    (∀ x v : Pos, ‖iteratedFDeriv ℝ 3 (fun w => mxob_k U hh B' s2 (x, w)) v‖ ≤
      C3 * (s2 / U) * ((hh / B') / U) ^ 3 * mxob_ind U B' hh x v) ∧
    (∀ x v : Pos, ‖fderiv ℝ (fun x' => mx_kH (mxob_k U hh B' s2) x' v) x v‖ ≤
      Cb * (s2 / (B' * U ^ 2) + s2 * (hh / B') ^ 2 / (hh * U ^ 2)) * mxob_ind U B' hh x v) ∧
    (∀ x y v F : Pos, |fderiv ℝ (fun x' => mx_kA (mxob_k U hh B' s2) x' v F) x y| ≤
      Cx * (s2 / U) * ((hh / B') / U) * (‖y‖ / B') * ‖F‖ * mxob_ind U B' hh x v)

lemma mxob_bounds : ∃ C2 C3 Cb Cx : ℝ, 0 ≤ C2 ∧ 0 ≤ C3 ∧ 0 ≤ Cb ∧ 0 ≤ Cx ∧ mxob_Bounds C2 C3 Cb Cx := by
  obtain ⟨A, hA⟩ := mx_ga_b2
  obtain ⟨B, hB⟩ := mx_ga_b4
  obtain ⟨X, hX⟩ := mx_ga_b2x
  refine ⟨max A 0, max A 0, max B 0, max X 0, le_max_right _ _, le_max_right _ _, le_max_right _ _,
    le_max_right _ _, fun U hh B' s2 hU hB' h1000 hs2 => ?_⟩
  have hhh : 0 < hh := by linarith
  have hk := mxob_k_cd U hh B' s2 hU
  have hsU : 0 ≤ s2 / U := div_nonneg hs2 hU.le
  have hℓ : 0 ≤ (hh / B') / U := div_nonneg (div_nonneg hhh.le hB'.le) hU.le
  have hmono : ∀ (a P : ℝ), 0 ≤ P → ∀ x v : Pos,
      a * P * mxob_ind U B' hh x v ≤ max a 0 * P * mxob_ind U B' hh x v := fun a P hP x v =>
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hP) (mxob_ind_nonneg _ _ _ _ _)
  have hb2 : ∀ m : ℕ, m ≤ 3 → ∀ x v : Pos, ‖iteratedFDeriv ℝ m (fun w => mxob_k U hh B' s2 (x, w)) v‖ ≤
      max A 0 * (s2 / U) * ((hh / B') / U) ^ m * mxob_ind U B' hh x v := by
    intro m hm x v
    have h := hA U hh B' s2 x v hU hB' h1000 hs2 m hm
    have h' : ‖iteratedFDeriv ℝ m (fun w => mxob_k U hh B' s2 (x, w)) v‖ ≤
        A * ((s2 / U) * ((hh / B') / U) ^ m) * mxob_ind U B' hh x v := by
      unfold mxob_ind mxob_k
      refine h.trans (le_of_eq ?_)
      split_ifs <;> ring
    refine h'.trans ((hmono A _ (mul_nonneg hsU (pow_nonneg hℓ m)) x v).trans (le_of_eq (by ring)))
  refine ⟨fun x v => ?_, hb2 3 le_rfl, fun x v => ?_, fun x y v F => ?_⟩
  · refine le_trans (le_of_eq ?_) (hb2 2 (by norm_num) x v)
    exact mxob_norm_fderiv2 (fun w => mxob_k U hh B' s2 (x, w)) v
  · have hP : 0 ≤ s2 / (B' * U ^ 2) + s2 * (hh / B') ^ 2 / (hh * U ^ 2) := by
      refine add_nonneg (div_nonneg hs2 (by positivity)) (div_nonneg (mul_nonneg hs2 (sq_nonneg _)) ?_)
      positivity
    have hd : DifferentiableAt ℝ (fun x' => mx_kH (mxob_k U hh B' s2) x' v) x :=
      (((mx_kH_cd hk).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) x
    refine mxob_opNorm_fderiv hd (mul_nonneg (mul_nonneg (le_max_right _ _) hP) (mxob_ind_nonneg _ _ _ _ _))
      fun a b => ?_
    have e : (fun x' => mx_kH (mxob_k U hh B' s2) x' v a b) =
        fun x' => iteratedFDeriv ℝ 2 (fun v' => mx_ga U hh B' s2 x' v') v ![a, b] := by
      funext x'
      rw [iteratedFDeriv_two_apply]
      rfl
    rw [e]
    have h := hB U hh B' s2 x v a b hU hB' h1000 hs2
    have h' : |fderiv ℝ (fun x' => iteratedFDeriv ℝ 2 (fun v' => mx_ga U hh B' s2 x' v') v ![a, b]) x v| ≤
        B * (s2 / (B' * U ^ 2) + s2 * (hh / B') ^ 2 / (hh * U ^ 2)) * mxob_ind U B' hh x v * (‖a‖ * ‖b‖) := by
      unfold mxob_ind
      refine h.trans (le_of_eq ?_)
      split_ifs <;> ring
    refine h'.trans ?_
    refine le_trans (mul_le_mul_of_nonneg_right (hmono B _ hP x v)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))) (le_of_eq (by ring))
  · -- commute the derivatives in `x` and `v`
    have hΦ : ContDiff ℝ (⊤ : ℕ∞) (mxob_k U hh B' s2) := hk
    have hd1 : Differentiable ℝ (mxob_k U hh B' s2) := hΦ.differentiable (by simp)
    have hd2 : Differentiable ℝ (fderiv ℝ (mxob_k U hh B' s2)) :=
      (hΦ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)
    have hsym : IsSymmSndFDerivAt ℝ (mxob_k U hh B' s2) (x, v) :=
      hΦ.contDiffAt.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
    have happ : ∀ (w : Phase) (z d : Phase), fderiv ℝ (fun p => fderiv ℝ (mxob_k U hh B' s2) p w) z d =
        fderiv ℝ (fderiv ℝ (mxob_k U hh B' s2)) z d w := by
      intro w z d
      have h := (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp z (hd2 z).hasFDerivAt
      have e : (fun p => fderiv ℝ (mxob_k U hh B' s2) p w) =
          (ContinuousLinearMap.apply ℝ ℝ w) ∘ fderiv ℝ (mxob_k U hh B' s2) := rfl
      rw [e, h.fderiv]; rfl
    have hda : ∀ w : Phase, Differentiable ℝ (fun p => fderiv ℝ (mxob_k U hh B' s2) p w) :=
      fun w => hd2.clm_apply (differentiable_const w)
    have eL : (fun x' => mx_kA (mxob_k U hh B' s2) x' v F) =
        fun x' => (fun p => fderiv ℝ (mxob_k U hh B' s2) p (0, F)) (x', v) := by
      funext x'
      exact mx_fd_snd hd1 x' v F
    have eR : (fun v' => fderiv ℝ (fun x' => mx_ga U hh B' s2 x' v') x y) =
        fun v' => (fun p => fderiv ℝ (mxob_k U hh B' s2) p (y, 0)) (x, v') := by
      funext v'
      exact mx_fd_fst hd1 x v' y
    have hL : fderiv ℝ (fun x' => mx_kA (mxob_k U hh B' s2) x' v F) x y =
        fderiv ℝ (fun v' => fderiv ℝ (fun x' => mx_ga U hh B' s2 x' v') x y) v F := by
      rw [eL, eR, mx_fd_fst_gen (hda (0, F)) x v y, mx_fd_snd_gen (hda (y, 0)) x v F, happ, happ]
      exact hsym (y, 0) (0, F)
    rw [hL]
    have h := hX U hh B' s2 x y v hU hB' h1000 hs2 1 le_rfl
    have h' : ‖iteratedFDeriv ℝ 1 (fun v' => fderiv ℝ (fun x' => mx_ga U hh B' s2 x' v') x y) v‖ ≤
        X * ((s2 / U) * ((hh / B') / U) * (‖y‖ / B')) * mxob_ind U B' hh x v := by
      unfold mxob_ind
      refine h.trans (le_of_eq ?_)
      split_ifs <;> ring
    rw [norm_iteratedFDeriv_one] at h'
    rw [← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm _ F).trans ?_
    have hP : 0 ≤ (s2 / U) * ((hh / B') / U) * (‖y‖ / B') :=
      mul_nonneg (mul_nonneg hsU hℓ) (div_nonneg (norm_nonneg _) hB'.le)
    refine (mul_le_mul_of_nonneg_right (h'.trans (hmono X _ hP x v)) (norm_nonneg F)).trans (le_of_eq (by ring))

end ChaosF.Proofs
