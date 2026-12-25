module

public import ChaosF.Section7.RestartDefs
public import ChaosF.Section6.Proofs.GuardIntegrals
public import ChaosF.Section3.Proofs.HistoryCont
public import ChaosF.Setting.Sanity

@[expose] public section

namespace ChaosF.Proofs
open Set MeasureTheory Finset
open ChaosF.S6 ChaosF.S7
set_option backward.isDefEq.respectTransparency false

/-- A force integral transports position and velocity to the same observation time `t`. -/
theorem pth_affine_duhamel (a b t : ℝ) (X V A : ℝ → Pos)
    (hX : ∀ u ∈ uIcc a b, HasDerivAt X (V u) u)
    (hV : ∀ u ∈ uIcc a b, HasDerivAt V (A u) u)
    (hA : ContinuousOn A (uIcc a b)) :
    X b + (t - b) • V b = X a + (t - a) • V a + ∫ u in a..b, (t - u) • A u := by
  let Y := fun u => X u + (t - u) • V u
  have hd (u : ℝ) (hu : u ∈ uIcc a b) : HasDerivAt Y ((t - u) • A u) u := by
    have ht : HasDerivAt (fun w : ℝ => t - w) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub t
    have hd := (hX u hu).add (ht.smul (hV u hu))
    change HasDerivAt Y (V u + ((t - u) • A u + (-1 : ℝ) • V u)) u at hd
    simpa [neg_smul, add_assoc, add_comm, add_left_comm] using hd
  have hi : IntervalIntegrable (fun u => (t - u) • A u) volume a b :=
    (((show ContinuousOn (fun u : ℝ => t - u) (uIcc a b) from
      continuousOn_const.sub continuousOn_id).smul hA)).intervalIntegrable
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  change (∫ u in a..b, (t - u) • A u) =
    (X b + (t - b) • V b) - (X a + (t - a) • V a) at he
  rw [he]
  abel

/-- In an unclipped predictor the reference mean field cancels exactly with the correction. -/
theorem pth_unclipped_affine {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (i j : Fin N) (hden : F.den s Z i j = 1) (t : ℝ) (ht : t ∈ Icc s F.θ) :
    (F.pred s Z i j t).1 = (Z i).1 + (t - s) • (Z i).2 +
      ∫ u in s..t, (t - u) • (charge N • ∑ k ∈ (Finset.univ.erase i).erase j,
        F.KR (F.rel s Z i k u).1) := by
  let J := uIcc s t
  let G := fun u => charge N • ∑ k ∈ (Finset.univ.erase i).erase j, F.KR (F.rel s Z i k u).1
  let H := fun u => E F.E.f u (F.path s Z i u).1
  let X := fun u => (F.path s Z i u).1
  let V := fun u => (F.path s Z i u).2
  have hJ : J ⊆ Icc F.α F.θ := by
    change uIcc s t ⊆ _
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc h.mem.1 ht.2
  have hpad : 0 < pad := h.env.data.pad_pos
  have hW (u : ℝ) (hu : u ∈ Icc F.α F.θ) : u ∈ paddedWindow F.E.T pad :=
    ⟨by linarith [h.ok.start, hu.1], by linarith [h.ok.stop, hu.2]⟩
  have hJ' : J ⊆ Ioo (-pad / 2) (F.E.T + pad / 2) := by
    intro u hu
    have hu' := hJ hu
    exact ⟨by linarith [h.ok.start, hu'.1], by linarith [h.ok.stop, hu'.2]⟩
  have hX (u : ℝ) (hu : u ∈ J) : HasDerivAt X (V u) u :=
    (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u
      (h.env.flow.deriv s (hW s h.mem) u (hW u (hJ hu)) (Z i))
  have hV (u : ℝ) (hu : u ∈ J) : HasDerivAt V (H u) u :=
    (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u
      (h.env.flow.deriv s (hW s h.mem) u (hW u (hJ hu)) (Z i))
  have hGc : ContinuousOn G J :=
    (show ContinuousOn (fun _ : ℝ => charge N) J from continuousOn_const).smul
      (continuousOn_finsetSum _ fun k _ => h.ok.trunc.smooth.continuous.comp_continuousOn
        ((guard_rel_cont s Z P Bs T pad Cf cf h i k).fst.mono hJ))
  have hAc : ContinuousOn (F.acc s Z i j) J := (cap_acc_cont s Z P Bs T pad Cf cf h i j).mono hJ'
  have heq (u : ℝ) : G u - F.acc s Z i j u = H u := by
    change G u - (G u - H u) = H u
    abel
  have hHc : ContinuousOn H J := (hGc.sub hAc).congr (fun u _ => (heq u).symm)
  have hd := pth_affine_duhamel s t t X V H hX hV hHc
  have hs : F.path s Z i s = Z i := h.env.flow.self s (hW s h.mem) (Z i)
  simp only [sub_self, zero_smul, add_zero, X, V, hs] at hd
  have hweight : ContinuousOn (fun u : ℝ => t - u) J := continuousOn_const.sub continuousOn_id
  have hmix : (∫ u in s..t, (t - u) • F.acc s Z i j u) =
      (∫ u in s..t, (t - u) • G u) - ∫ u in s..t, (t - u) • H u := by
    change (∫ u in s..t, (t - u) • (G u - H u)) = _
    simp_rw [smul_sub]
    have hGi : IntervalIntegrable (fun u => (t-u) • G u) volume s t :=
      (hweight.smul hGc).intervalIntegrable
    have hHi : IntervalIntegrable (fun u => (t-u) • H u) volume s t :=
      (hweight.smul hHc).intervalIntegrable
    exact intervalIntegral.integral_sub hGi hHi
  unfold Pred.pred
  rw [hden, inv_one, one_smul]
  change (F.path s Z i t).1 + (∫ u in s..t, (t-u) • F.acc s Z i j u) =
    (Z i).1 + (t - s) • (Z i).2 + ∫ u in s..t, (t-u) • G u
  rw [hd, hmix]
  abel

theorem pth_physical_force_cont {N : ℕ} (E : Env) (Z : ℝ → Config N)
    (hZ : E.Solution Z) (hcut : Cutoff E.ζ) (hε : 0 < E.ε N) (i k : Fin N) (hik : i ≠ k) :
    Continuous (fun u => E.K N ((Z u i).1 - (Z u k).1)) := by
  have hZc : Continuous Z := continuous_iff_continuousAt.mpr fun t => (hZ.2 t).continuousAt
  have hx : Continuous (fun u => (Z u i).1 - (Z u k).1) :=
    (continuous_fst.comp ((continuous_apply i).comp hZc)).sub
      (continuous_fst.comp ((continuous_apply k).comp hZc))
  rw [continuous_iff_continuousAt]
  intro t
  exact ContinuousAt.comp (f := fun u => (Z u i).1 - (Z u k).1)
    (coreForce_contAt hcut.smooth.continuousOn hε (sub_ne_zero.mpr (hZ.1 t i k hik))) hx.continuousAt

/-- The affine launch terms at the ends of a physical step differ by its weighted force. -/
theorem pth_physical_affine {N : ℕ} (L : Restart N) (E : Env) (Z : ℝ → Config N)
    (hZ : E.Solution Z) (hcut : Cutoff E.ζ) (hε : 0 < E.ε N) (t : ℝ) (i : Fin N) :
    (Z L.I.b i).1 + (t - L.I.b) • (Z L.I.b i).2 = (Z L.I.a i).1 + (t - L.I.a) • (Z L.I.a i).2 +
      ∫ u in L.I.a..L.I.b, (t - u) • (charge N • ∑ k ∈ Finset.univ.erase i,
        E.K N ((Z u i).1 - (Z u k).1)) := by
  let A := fun u => charge N • ∑ k ∈ Finset.univ.erase i, E.K N ((Z u i).1 - (Z u k).1)
  have hconf (u : ℝ) : HasDerivAt (fun w => Z w i) (newtonField E.ζ E.β (Z u) i) u :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Phase) i).hasFDerivAt.comp_hasDerivAt u (hZ.2 u)
  have hX (u : ℝ) : HasDerivAt (fun w => (Z w i).1) (Z u i).2 u :=
    (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u (hconf u)
  have hV (u : ℝ) : HasDerivAt (fun w => (Z w i).2) (A u) u :=
    (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt u (hconf u)
  have hC : Continuous A :=
    (continuous_finsetSum _ fun k hk =>
      pth_physical_force_cont E Z hZ hcut hε i k (Finset.ne_of_mem_erase hk).symm).const_smul (charge N)
  exact pth_affine_duhamel _ _ t _ _ A (fun u _ => hX u) (fun u _ => hV u) hC.continuousOn

/-- The direct physical impulse has the same scalar bound in either orientation. -/
theorem pth_dirImp_symm {F : Pred} {N : ℕ} (L : Restart N) (Z : ℝ → Config N)
    (i j : Fin N) (t : ℝ) : dirImp F L Z j i t = dirImp F L Z i j t := by
  unfold dirImp
  congr 1
  apply intervalIntegral.integral_congr
  intro u _
  change (t-u) * ‖F.E.K N ((Z u j).1 - (Z u i).1)‖ =
    (t-u) * ‖F.E.K N ((Z u i).1 - (Z u j).1)‖
  rw [show (Z u j).1 - (Z u i).1 = -((Z u i).1 - (Z u j).1) by abel]
  change (t-u) * ‖coreForce F.E.ζ (F.E.ε N) (-((Z u i).1 - (Z u j).1))‖ = _
  rw [coreForce_neg, norm_neg, Env.K]

/-- A positive time weight can be pulled out of the absolute row integral at its upper bound. -/
theorem pth_weighted_force_bound {N : ℕ} (V : Finset (Fin N)) (g : Fin N → ℝ → Pos)
    (a b t ℓ : ℝ) (hab : a ≤ b) (ht : b ≤ t) (hℓ : t - a ≤ ℓ)
    (hg : ∀ k ∈ V, ContinuousOn (g k) (Icc a b)) :
    ‖∫ u in a..b, (t-u) • (charge N • ∑ k ∈ V, g k u)‖ ≤
      ℓ * (charge N * ∑ k ∈ V, ∫ u in a..b, ‖g k u‖) := by
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hℓ₀ : 0 ≤ ℓ := by linarith
  have hi (k : Fin N) (hk : k ∈ V) : IntervalIntegrable (fun u => ‖g k u‖) volume a b :=
    (hg k hk).norm.intervalIntegrable_of_Icc hab
  have hm : IntervalIntegrable (fun u => (ℓ * charge N) * ∑ k ∈ V, ‖g k u‖) volume a b :=
    ((continuousOn_finsetSum V fun k hk => (hg k hk).norm).intervalIntegrable_of_Icc hab).const_mul _
  refine (intervalIntegral.norm_integral_le_of_norm_le hab (ae_of_all _ fun u hu => ?_) hm).trans_eq ?_
  · have htu : 0 ≤ t - u := sub_nonneg.mpr (hu.2.trans ht)
    have htuℓ : t - u ≤ ℓ := by linarith [hu.1]
    rw [norm_smul, norm_smul, Real.norm_of_nonneg htu, Real.norm_of_nonneg hq]
    exact (mul_le_mul htuℓ (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hq)
      (by positivity) hℓ₀).trans_eq (by ring)
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum hi]
    ring

/-- For the partner's physical force retain the actual time weight up to the observation time. -/
theorem pth_direct_force_bound {F : Pred} {N : ℕ} (L : Restart N) (Z : ℝ → Config N)
    (hab : L.I.a ≤ L.I.b) (i j : Fin N) (t : ℝ) (ht : L.I.b ≤ t) :
    ‖∫ u in L.I.a..L.I.b, (t-u) • (charge N • F.E.K N ((Z u i).1 - (Z u j).1))‖ ≤
      dirImp F L Z i j t := by
  have hq : 0 ≤ charge N := by unfold charge; positivity
  refine (intervalIntegral.norm_integral_le_integral_norm hab).trans_eq ?_
  unfold dirImp
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le hab] at hu
  have htu : 0 ≤ t-u := sub_nonneg.mpr (hu.2.trans ht)
  change ‖(t-u) • (charge N • F.E.K N ((Z u i).1 - (Z u j).1))‖ = _
  rw [norm_smul, norm_smul, Real.norm_of_nonneg htu, Real.norm_of_nonneg hq]
  ring


end ChaosF.Proofs
