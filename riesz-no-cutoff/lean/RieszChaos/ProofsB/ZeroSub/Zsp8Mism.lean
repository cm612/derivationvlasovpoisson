module

public import RieszChaos.ProofsB.ZeroSub.ZspDefs
public import RieszChaos.ProofsB.ZeroSub.Zsp1Aux
public import RieszChaos.ProofsB.ZeroSub.Zsp8Aux
public import RieszChaos.ProofsB.Zero.ZerTVMain
public import RieszChaos.ProofsB.InfoData.PairMoment
public import RieszChaos.ProofsB.ZeroSub.ZsbLayers

/-! # L8 `zsp_8_mism`: the second field mismatch is `O(1/N)` in `L¹` of the product law -/

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory RieszChaos.Proofs
open scoped ENNReal Topology InnerProductSpace

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ} {χ : ℝ → ℝ}

/-- Pair moment of a nonnegative weight under an i.i.d. product law. -/
theorem zsp8_pair {μ : Measure Phase} [IsProbabilityMeasure μ] {w : Phase → ℝ}
    (hw0 : ∀ x, 0 ≤ w x) (hwm : Measurable w) {W : ℝ} (hW : ∫⁻ x, ENNReal.ofReal (w x) ∂μ ≤ ENNReal.ofReal W)
    (hW0 : 0 ≤ W) {c1 : ℝ} (hc1 : 0 ≤ c1) (N : ℕ) (i j : Fin N) (hij : i ≠ j) :
    ∫⁻ Z : Fin N → Phase, ENNReal.ofReal (c1 * (w (Z i) * w (Z j)))
      ∂(Measure.pi fun _ : Fin N => μ) ≤ ENNReal.ofReal (c1 * (W * W)) := by
  have hK : Measurable (fun p : Phase × Phase => ENNReal.ofReal (c1 * (w p.1 * w p.2))) :=
    ENNReal.measurable_ofReal.comp
      (measurable_const.mul ((hwm.comp measurable_fst).mul (hwm.comp measurable_snd)))
  rw [w1_lintegral_pair_pi μ N i j hij _ hK]
  have hin : ∀ x, ∫⁻ y, ENNReal.ofReal (c1 * (w x * w y)) ∂μ =
      ENNReal.ofReal (c1 * w x) * ∫⁻ y, ENNReal.ofReal (w y) ∂μ := by
    intro x
    calc ∫⁻ y, ENNReal.ofReal (c1 * (w x * w y)) ∂μ
        = ∫⁻ y, ENNReal.ofReal (c1 * w x) * ENNReal.ofReal (w y) ∂μ :=
          lintegral_congr fun y => by
            rw [← ENNReal.ofReal_mul (mul_nonneg hc1 (hw0 x)), mul_assoc]
      _ = ENNReal.ofReal (c1 * w x) * ∫⁻ y, ENNReal.ofReal (w y) ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hout : ∫⁻ x, ENNReal.ofReal (c1 * w x) ∂μ = ENNReal.ofReal c1 * ∫⁻ x, ENNReal.ofReal (w x) ∂μ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun x => by rw [ENNReal.ofReal_mul hc1]
  calc ∫⁻ x, ∫⁻ y, ENNReal.ofReal (c1 * (w x * w y)) ∂μ ∂μ
      = ∫⁻ x, ENNReal.ofReal (c1 * w x) * ∫⁻ y, ENNReal.ofReal (w y) ∂μ ∂μ :=
        lintegral_congr fun x => hin x
    _ = (∫⁻ x, ENNReal.ofReal (c1 * w x) ∂μ) * ∫⁻ y, ENNReal.ofReal (w y) ∂μ :=
        lintegral_mul_const' _ _ (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hW)
    _ = ENNReal.ofReal c1 * (∫⁻ x, ENNReal.ofReal (w x) ∂μ) * (∫⁻ x, ENNReal.ofReal (w x) ∂μ) := by
        rw [hout]
    _ ≤ ENNReal.ofReal c1 * ENNReal.ofReal W * ENNReal.ofReal W := by gcongr
    _ = ENNReal.ofReal (c1 * (W * W)) := by
        rw [ENNReal.ofReal_mul hc1, ENNReal.ofReal_mul hW0, mul_assoc]

/-- Norm of a direction `(0, a)` in the phase space. -/
theorem zsp8_vec_norm {a : Pos} {δ : ℝ} (h0 : 0 ≤ δ) (ha : ‖a‖ ≤ δ) :
    ‖((0 : Pos), a)‖ ≤ δ := by
  rw [Prod.norm_def]
  exact max_le (by simpa using h0) ha

/-- Norm of a pair of phase directions of the form `((0, a), (0, b))`. -/
theorem zsp8_pair_norm {a b : Pos} {δ : ℝ} (h0 : 0 ≤ δ) (ha : ‖a‖ ≤ δ) (hb : ‖b‖ ≤ δ) :
    ‖((((0 : Pos), a) : Phase), (((0 : Pos), b) : Phase))‖ ≤ δ := by
  rw [Prod.norm_def]
  exact max_le (zsp8_vec_norm h0 ha) (zsp8_vec_norm h0 hb)

/-- The `i < j` summand of the pair majorant. -/
noncomputable def zsp8_term {N : ℕ} (c1 : ℝ) (w : Phase → ℝ) (i j : Fin N) (z : Fin N → Phase) : ℝ :=
  if i < j then c1 * (w (z i) * w (z j)) else 0

theorem zsp8_term_nonneg {N : ℕ} {c1 : ℝ} (hc1 : 0 ≤ c1) {w : Phase → ℝ} (hw0 : ∀ x, 0 ≤ w x)
    (i j : Fin N) (z : Fin N → Phase) : 0 ≤ zsp8_term c1 w i j z := by
  unfold zsp8_term
  split_ifs
  · exact mul_nonneg hc1 (mul_nonneg (hw0 _) (hw0 _))
  · exact le_rfl

theorem zsp8_term_meas {N : ℕ} (c1 : ℝ) {w : Phase → ℝ} (hwm : Measurable w) (i j : Fin N) :
    Measurable (zsp8_term c1 w i j) := by
  unfold zsp8_term
  by_cases h : i < j
  · simp only [h, if_true]
    exact measurable_const.mul ((hwm.comp (measurable_pi_apply i)).mul (hwm.comp (measurable_pi_apply j)))
  · simp only [h, if_false]
    exact measurable_const

/-- L8. Model: `zsb_extra_L1` (same summation with `N(N-1)/2` pairs), TeX L2140. -/
theorem zsp_8_mism (hα1 : 1 < α) (hα2 : α ≤ maxSubcriticalAlpha) (hf : FlatProfile α T f)
    (H : ZsbFamily α T f F (rieszField α f)) (D : LinearisedData α T f) (hχ : SmoothCutoff χ)
    (P : ZsbArray D F χ) (hP : ZsbRegular P) (hb : ZspBasic D F) :
    ∀ R : ℝ, ∀ hR : 0 < R, ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, ∀ hN : 1 ≤ N,
      ∀ s ∈ processTimeInterval T, ∃ e : Config N → ℝ≥0∞, Measurable e ∧
        (∫⁻ z, e z ∂productLaw (F N) s N) ≤ ENNReal.ofReal (C / N) ∧
        ∀ z, ∀ t ∈ Icc s T, ENNReal.ofReal |zspMism D P R hR N hN s t z| ≤ e z := by
  intro R hR
  obtain ⟨Cb, hCb0, hKd⟩ := hP.2.1 R hR (1 / 16) (by norm_num) (by norm_num)
  obtain ⟨MΦ, hMΦ0, hΦd⟩ := hb.deriv
  obtain ⟨Cf, hCf0, hfield⟩ := H.field
  obtain ⟨c, hc, hw⟩ := zsp1_weight (T := T) (F := F)
    (fun N hN t ht => H.meas N t ht) (fun N hN t ht z => (H.trans N hN).positive t ht z)
    H.decay (1 / 8) (by norm_num) (by norm_num)
  have hcr : ENNReal.ofReal c.toReal = c := ENNReal.ofReal_toReal hc.ne
  refine ⟨Cb * MΦ * Cf * c.toReal ^ 2, by positivity, ?_⟩
  intro N hN s hs
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hsP : s ∈ profileTimeInterval T := ⟨hs.1, hs.2.trans (by linarith)⟩
  have hpos : ∀ z, 0 < F N s z := fun z => (H.trans N hN).positive s hsP z
  set w : Phase → ℝ := fun x => F N s x ^ (-(1 / 8 : ℝ)) with hwdef
  have hw0 : ∀ x, 0 ≤ w x := fun x => Real.rpow_nonneg (hpos x).le _
  have hwm : Measurable w := (H.meas N s hsP).pow_const _
  haveI : IsProbabilityMeasure (oneParticleMeasure (F N s)) :=
    zer_oneParticle_isProb _ (H.prob N s hsP)
  have hW : ∫⁻ x, ENNReal.ofReal (w x) ∂(oneParticleMeasure (F N s)) ≤ ENNReal.ofReal c.toReal := by
    rw [hcr]; exact (hw N hN s hsP).1
  have hδ0 : 0 ≤ Cf * (N : ℝ) ^ (-2 : ℝ) :=
    mul_nonneg hCf0 (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  have hN2 : (N : ℝ) ^ (-2 : ℝ) = ((N : ℝ) ^ 2)⁻¹ := by
    rw [Real.rpow_neg (Nat.cast_nonneg N), Real.rpow_two]
  set δ : ℝ := Cf * (N : ℝ) ^ (-2 : ℝ) with hδ
  have hfd : ∀ x : Pos, ‖rieszField α (F N) s x - rieszField α f s x‖ ≤ δ := by
    intro x
    rw [norm_sub_rev]
    exact (hfield N hN s hsP x).2
  set A : ℝ := Cb * MΦ * δ with hA
  have hA0 : 0 ≤ A := mul_nonneg (mul_nonneg hCb0 hMΦ0) hδ0
  set c1 : ℝ := (N : ℝ)⁻¹ * A with hc1def
  have hc10 : 0 ≤ c1 := mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg N)) hA0
  -- pointwise bound of each pair term of the mismatch
  have hpair : ∀ (z : Config N) (i j : Fin N), i < j → ∀ t ∈ Icc s T,
      ‖fderiv ℝ (fun p : Phase × Phase => zspPhys D P R hR N hN s t p.1 p.2) (z i, z j)
        ((0, rieszField α (F N) s (position (z i)) - rieszField α f s (position (z i))),
         (0, rieszField α (F N) s (position (z j)) - rieszField α f s (position (z j))))‖
        ≤ A * (w (z i) * w (z j)) := by
    intro z i j hij t ht
    have htP : t ∈ profileTimeInterval T := ⟨hs.1.trans ht.1, ht.2.trans (by linarith)⟩
    have hK := (hKd N hN s hsP t htP).1
    have hfun : (fun p : Phase × Phase => zspPhys D P R hR N hN s t p.1 p.2) =
        fun q : Phase × Phase => (P R hR N hN).P s t (D.Φ 0 s q.1) (D.Φ 0 s q.2) := rfl
    rw [hfun]
    have hd := zsp8_dir (K := (P R hR N hN).P s t) (Φ := D.Φ 0 s) hK (hΦd s hsP).1 (MΦ := MΦ)
      (fun x => (hΦd s hsP).2 x) (z i, z j)
      ((0, rieszField α (F N) s (position (z i)) - rieszField α f s (position (z i))),
       (0, rieszField α (F N) s (position (z j)) - rieszField α f s (position (z j))))
    have h1 := ((hKd N hN s hsP t htP).2.2 (D.Φ 0 s (z i)) (D.Φ 0 s (z j))).2.2
    rw [← hb.density N hN s hsP (z i), ← hb.density N hN s hsP (z j)] at h1
    have hexp : (-(2 * (1 / 16 : ℝ))) = -(1 / 8 : ℝ) := by norm_num
    rw [hexp] at h1
    have hkb : ‖fderiv ℝ (Function.uncurry ((P R hR N hN).P s t)) (D.Φ 0 s (z i), D.Φ 0 s (z j))‖
        ≤ Cb * F N s (z i) ^ (-(1 / 8 : ℝ)) * F N s (z j) ^ (-(1 / 8 : ℝ)) := by
      refine le_trans ?_ h1
      exact le_trans (le_add_of_nonneg_left (abs_nonneg _))
        (le_trans (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_right (norm_nonneg _)))
    have hdn := zsp8_pair_norm hδ0 (hfd (position (z i))) (hfd (position (z j)))
    refine le_trans hd ?_
    calc _ ≤ (Cb * w (z i) * w (z j)) * (MΦ * δ) :=
          mul_le_mul hkb (mul_le_mul_of_nonneg_left hdn hMΦ0) (mul_nonneg hMΦ0 (norm_nonneg _))
            (mul_nonneg (mul_nonneg hCb0 (hw0 _)) (hw0 _))
      _ = A * (w (z i) * w (z j)) := by rw [hA]; ring
  -- the mismatch is bounded by the pair majorant
  have hmism : ∀ z : Config N, ∀ t ∈ Icc s T,
      |zspMism D P R hR N hN s t z| ≤ ∑ i, ∑ j, zsp8_term c1 w i j z := by
    intro z t ht
    have hX : ∀ i j : Fin N,
        |(if i < j then fderiv ℝ (fun p : Phase × Phase => zspPhys D P R hR N hN s t p.1 p.2) (z i, z j)
          ((0, rieszField α (F N) s (position (z i)) - rieszField α f s (position (z i))),
           (0, rieszField α (F N) s (position (z j)) - rieszField α f s (position (z j))))
          else 0)| ≤ if i < j then A * (w (z i) * w (z j)) else 0 := by
      intro i j
      split_ifs with h
      · rw [← Real.norm_eq_abs]
        exact hpair z i j h t ht
      · simp
    unfold zspMism
    rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg N))]
    refine le_trans (mul_le_mul_of_nonneg_left
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _))
      (inv_nonneg.2 (Nat.cast_nonneg N))) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    refine le_trans (mul_le_mul_of_nonneg_left (hX i j) (inv_nonneg.2 (Nat.cast_nonneg N))) (le_of_eq ?_)
    unfold zsp8_term
    split_ifs with h
    · rw [hc1def]; ring
    · ring
  have hwm' : Measurable (fun x => F N s x ^ (-(1 / 8 : ℝ))) := hwm
  have hGm : Measurable (fun z : Config N => ∑ i, ∑ j, zsp8_term c1 w i j z) :=
    Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => zsp8_term_meas c1 hwm i j
  refine ⟨fun z => ENNReal.ofReal (∑ i, ∑ j, zsp8_term c1 w i j z),
    ENNReal.measurable_ofReal.comp hGm, ?_, fun z t ht => ENNReal.ofReal_le_ofReal (hmism z t ht)⟩
  have hofsum : ∀ z : Config N, ENNReal.ofReal (∑ i, ∑ j, zsp8_term c1 w i j z) =
      ∑ i, ∑ j, ENNReal.ofReal (zsp8_term c1 w i j z) := by
    intro z
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ =>
      zsp8_term_nonneg hc10 hw0 i j z)]
    exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_sum_of_nonneg fun j _ =>
      zsp8_term_nonneg hc10 hw0 i j z
  have hbd : ∀ i j : Fin N, ∫⁻ z, ENNReal.ofReal (zsp8_term c1 w i j z)
      ∂(Measure.pi fun _ : Fin N => oneParticleMeasure (F N s)) ≤
      ENNReal.ofReal (c1 * (c.toReal * c.toReal)) := by
    intro i j
    by_cases h : i < j
    · calc ∫⁻ z, ENNReal.ofReal (zsp8_term c1 w i j z)
            ∂(Measure.pi fun _ : Fin N => oneParticleMeasure (F N s))
          = ∫⁻ z, ENNReal.ofReal (c1 * (w (z i) * w (z j)))
            ∂(Measure.pi fun _ : Fin N => oneParticleMeasure (F N s)) :=
            lintegral_congr fun z => by unfold zsp8_term; rw [if_pos h]
        _ ≤ ENNReal.ofReal (c1 * (c.toReal * c.toReal)) :=
            zsp8_pair hw0 hwm hW ENNReal.toReal_nonneg hc10 N i j (ne_of_lt h)
    · simp only [zsp8_term, if_neg h, ENNReal.ofReal_zero, lintegral_zero]
      positivity
  have hmeasT : ∀ i j : Fin N, Measurable (fun z : Config N => ENNReal.ofReal (zsp8_term c1 w i j z)) :=
    fun i j => ENNReal.measurable_ofReal.comp (zsp8_term_meas c1 hwm i j)
  rw [show productLaw (F N) s N = Measure.pi (fun _ : Fin N => oneParticleMeasure (F N s)) from rfl]
  calc ∫⁻ z, ENNReal.ofReal (∑ i, ∑ j, zsp8_term c1 w i j z)
        ∂(Measure.pi fun _ : Fin N => oneParticleMeasure (F N s))
      = ∫⁻ z, ∑ i, ∑ j, ENNReal.ofReal (zsp8_term c1 w i j z)
        ∂(Measure.pi fun _ : Fin N => oneParticleMeasure (F N s)) := lintegral_congr fun z => hofsum z
    _ = ∑ i, ∑ j, ∫⁻ z, ENNReal.ofReal (zsp8_term c1 w i j z)
        ∂(Measure.pi fun _ : Fin N => oneParticleMeasure (F N s)) := by
        rw [lintegral_finsetSum _ fun i _ => Finset.measurable_sum _ fun j _ => hmeasT i j]
        exact Finset.sum_congr rfl fun i _ => lintegral_finsetSum _ fun j _ => hmeasT i j
    _ ≤ ∑ i, ∑ j, ENNReal.ofReal (c1 * (c.toReal * c.toReal)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hbd i j
    _ = ENNReal.ofReal (Cb * MΦ * Cf * c.toReal ^ 2 / N) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N),
          ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
        congr 1
        rw [hc1def, hA, hδ, hN2]
        field_simp

end RieszChaos.ProofsB

