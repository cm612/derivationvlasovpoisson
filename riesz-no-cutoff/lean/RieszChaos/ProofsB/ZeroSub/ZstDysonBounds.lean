module

public import RieszChaos.ProofsB.VarSup.ProcessGenBounds
public import RieszChaos.ProofsB.FlatDyson

@[expose] public section

open Filter MeasureTheory Set RieszChaos.I1
open scoped Topology

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

theorem zst_dyson_lip {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : FlatProfile α T f) (h1 : 1 < α) (hm : α ≤ maxSubcriticalAlpha)
    (D : LinearisedData α T f) (φ : ProcessTest f T) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u ∈ processTimeInterval T, ∀ v ∈ processTimeInterval T,
      ∀ s ∈ processTimeInterval T, s ≤ u → s ≤ v → ∀ z,
        |I1.dysonSol α f D.Φ φ u s z - I1.dysonSol α f D.Φ φ v s z| ≤ L * dist u v := by
  let I := processTimeInterval T
  let S := I1.dysonSol α f D.Φ φ
  let G (t r : ℝ) (z : Phase) := genAct α f D.Φ r (S t r) z
  have hα := isRieszExponent_of_le_maxSubcriticalAlpha h1 hm
  obtain ⟨C, hC, hS⟩ := flat_dysonSol_bound hf h1 hm D.frame φ
  obtain ⟨M, hM, hG⟩ := flat_genAct_bound_uniform hf hα D.frame
  obtain ⟨A, hA, hφ⟩ := φ.bound_time_deriv
  have hφlip (u v : ℝ) (hu : u ∈ I) (hv : v ∈ I) (z : Phase) :
      |φ.toFun u z - φ.toFun v z| ≤ A * |u-v| := by
    have hc := φ.contDiff.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun r hr => (⟨hr, mem_univ z⟩ : (r,z) ∈ I ×ˢ (univ : Set Phase)))
    have hd (r : ℝ) (hr : r ∈ I) :
        HasDerivWithinAt (fun q => φ.toFun q z) (timeDerivOn T φ.toFun r z) I r :=
      (hc.differentiableOn one_ne_zero r hr).hasDerivWithinAt
    have hb (r : ℝ) (hr : r ∈ I) : ‖timeDerivOn T φ.toFun r z‖ ≤ A :=
      Real.norm_eq_abs _ ▸ hφ r hr z
    simpa only [Real.norm_eq_abs] using
      (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb hv hu
  have hSc (t r : ℝ) (ht : t ∈ I) (hr : r ∈ I) : Continuous (S t r) :=
    (flat_dysonSol_continuous hf h1 hm D.frame φ).comp_continuous
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      (fun _ => ⟨ht, hr, mem_univ _⟩)
  have hGc (t : ℝ) (ht : t ∈ I) (z : Phase) : ContinuousOn (fun r => G t r z) I :=
    (flat_dysonFullIntegrand_continuous hf h1 hm D.frame φ).comp
      ((continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn)
      (fun _ hr => ⟨ht, hr, mem_univ z⟩)
  have hGi (t : ℝ) (ht : t ∈ I) (z : Phase) (a b : ℝ) (ha : a ∈ I) (hb : b ∈ I) :
      IntervalIntegrable (fun r => G t r z) volume a b :=
    (hGc t ht z |>.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  let κ := 2*M+1
  have hκ : 0 < κ := by dsimp [κ]; linarith
  let L := (2*(A+M*C))*Real.exp (κ*T)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hordered (u v : ℝ) (hu : u ∈ I) (hv : v ∈ I) (huv : u ≤ v) :
      ∀ s ∈ I, s ≤ u → ∀ z, |S u s z - S v s z| ≤ L * dist u v := by
    let w (r : ℝ) (z : Phase) := Real.exp (-(κ*(u-r))) * |S u r z - S v r z|
    let W := {a : ℝ | ∃ r ∈ Icc 0 u, ∃ z, a = w r z}
    let B := sSup W
    have hsub : Icc 0 u ⊆ I := Icc_subset_Icc_right hu.2
    have hWne : W.Nonempty := ⟨w 0 0, 0, ⟨le_rfl, hu.1⟩, 0, rfl⟩
    have hWbdd : BddAbove W := by
      refine ⟨2*C, ?_⟩
      rintro a ⟨r, hr, z, rfl⟩
      have hw : Real.exp (-(κ*(u-r))) ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (neg_nonpos.mpr (mul_nonneg hκ.le (sub_nonneg.mpr hr.2)))
      have hdiff : |S u r z - S v r z| ≤ 2*C := by
        have hh := norm_sub_le (S u r z) (S v r z)
        simp only [Real.norm_eq_abs] at hh
        linarith [hS u hu r (hsub hr) z, hS v hv r (hsub hr) z]
      exact (mul_le_mul_of_nonneg_right hw (abs_nonneg _)).trans (by simpa using hdiff)
    have hwle (r : ℝ) (hr : r ∈ Icc 0 u) (z : Phase) : w r z ≤ B :=
      le_csSup hWbdd ⟨r,hr,z,rfl⟩
    have hB : 0 ≤ B := (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)).trans
      (hwle 0 ⟨le_rfl,hu.1⟩ 0)
    have hexp (r : ℝ) : Real.exp (κ*(u-r)) * Real.exp (-(κ*(u-r))) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hdif (r : ℝ) (hr : r ∈ Icc 0 u) (z : Phase) :
        |S u r z - S v r z| ≤ B * Real.exp (κ*(u-r)) := by
      have he := mul_le_mul_of_nonneg_left (hwle r hr z) (Real.exp_pos (κ*(u-r))).le
      rw [show w r z = Real.exp (-(κ*(u-r))) * |S u r z - S v r z| from rfl,
        ← mul_assoc, hexp, one_mul, mul_comm] at he
      exact he
    have hstep (s : ℝ) (hs : s ∈ Icc 0 u) (z : Phase) :
        |S u s z - S v s z| ≤ (A+M*C)*(v-u) +
          (M*B)*((Real.exp (κ*(u-s))-1)/κ) := by
      let H (r : ℝ) := G u r z - G v r z
      have hHi : IntervalIntegrable H volume s u :=
        (hGi u hu z s u (hsub hs) hu).sub (hGi v hv z s u (hsub hs) hu)
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hGi v hv z s u (hsub hs) hu) (hGi v hv z u v hu hv)
      have heq : S u s z - S v s z =
          (φ.toFun u z - φ.toFun v z) + (∫ r in u..v, G v r z) - (∫ r in s..u, H r) := by
        have hU : S u s z = φ.toFun u z - ∫ r in s..u, G u r z :=
          flat_dysonSol_integral_eq hf h1 hm D.frame φ hu (hsub hs) hs.2 z
        have hV : S v s z = φ.toFun v z - ∫ r in s..v, G v r z :=
          flat_dysonSol_integral_eq hf h1 hm D.frame φ hv (hsub hs) (hs.2.trans huv) z
        rw [hU, hV, ← hsplit, show H = fun r => G u r z - G v r z from rfl,
          intervalIntegral.integral_sub (hGi u hu z s u (hsub hs) hu)
            (hGi v hv z s u (hsub hs) hu)]
        ring
      have htail : |∫ r in u..v, G v r z| ≤ M*C*(v-u) := by
        rw [← Real.norm_eq_abs]
        rw [← abs_of_nonneg (sub_nonneg.mpr huv)]
        refine intervalIntegral.norm_integral_le_of_norm_le_const (f := fun r => G v r z) ?_
        intro r hr
        rw [uIoc_of_le huv] at hr
        exact hG (S v r) C hC (hS v hv r ⟨hu.1.trans hr.1.le, hr.2.trans hv.2⟩)
          r (mem_profileTimeInterval_of_mem_processTimeInterval
            ⟨hu.1.trans hr.1.le, hr.2.trans hv.2⟩) z
      have hmain : |∫ r in s..u, H r| ≤ (M*B)*((Real.exp (κ*(u-s))-1)/κ) := by
        rw [← Real.norm_eq_abs, ← varSup_dyson_exp_integral κ u s hκ,
          ← intervalIntegral.integral_const_mul]
        refine (intervalIntegral.norm_integral_le_integral_norm hs.2).trans
          (intervalIntegral.integral_mono_on hs.2 hHi.norm ?_ ?_)
        · exact (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
            (continuous_const.sub continuous_id)))).intervalIntegrable _ _
        · intro r hr
          have hru : r ∈ Icc 0 u := ⟨hs.1.trans hr.1, hr.2⟩
          have hri := hsub hru
          have hp := mem_profileTimeInterval_of_mem_processTimeInterval hri
          have hlin := flat_genAct_sub hf hα D.frame hp hC hC (hSc u r hu hri)
            (hSc v r hv hri) (hS u hu r hri) (hS v hv r hri) z
          change ‖G u r z - G v r z‖ ≤ _
          rw [← hlin, mul_assoc]
          exact hG _ _ (mul_nonneg hB (Real.exp_pos _).le) (hdif r hru) r hp z
      have htime := hφlip u v hu hv z
      rw [abs_of_nonpos (sub_nonpos.mpr huv), neg_sub] at htime
      rw [heq]
      have h1 := norm_sub_le ((φ.toFun u z - φ.toFun v z) + (∫ r in u..v, G v r z))
        (∫ r in s..u, H r)
      have h2 := norm_add_le (φ.toFun u z - φ.toFun v z) (∫ r in u..v, G v r z)
      simp only [Real.norm_eq_abs] at h1 h2
      linarith
    have hBbound : B ≤ 2*(A+M*C)*(v-u) := by
      have hBineq : B ≤ (A+M*C)*(v-u) + B/2 := by
        apply csSup_le hWne
        rintro a ⟨s,hs,z,rfl⟩
        let e := Real.exp (-(κ*(u-s)))
        have he0 : 0 ≤ e := (Real.exp_pos _).le
        have he1 : e ≤ 1 := by
          dsimp [e]
          rw [← Real.exp_zero]
          exact Real.exp_le_exp.mpr (neg_nonpos.mpr (mul_nonneg hκ.le (sub_nonneg.mpr hs.2)))
        have hAB : 0 ≤ (A+M*C)*(v-u) := by positivity
        change e * |S u s z - S v s z| ≤ _
        calc
          _ ≤ e * ((A+M*C)*(v-u) + (M*B)*((Real.exp (κ*(u-s))-1)/κ)) :=
            mul_le_mul_of_nonneg_left (hstep s hs z) he0
          _ = e * ((A+M*C)*(v-u)) + (M*B/κ)*(1-e) := by
            have hex : e * Real.exp (κ*(u-s)) = 1 := (mul_comm _ _).trans (hexp s)
            field_simp
            linear_combination (M*B) * hex
          _ ≤ (A+M*C)*(v-u) + B/2 := by
            apply add_le_add
            · simpa only [one_mul] using mul_le_mul_of_nonneg_right he1 hAB
            · have hMB : M*B/κ ≤ B/2 := by
                apply (div_le_iff₀ hκ).2
                dsimp [κ]
                nlinarith
              have hmul := mul_le_mul_of_nonneg_left (show 1-e ≤ 1 by linarith)
                (div_nonneg (mul_nonneg hM hB) hκ.le)
              exact (hmul.trans_eq (mul_one _)).trans hMB
      linarith
    intro s hs hsu z
    have hemax : Real.exp (κ*(u-s)) ≤ Real.exp (κ*T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hu.2,hs.1]) hκ.le)
    calc
      _ ≤ B * Real.exp (κ*(u-s)) := hdif s ⟨hs.1,hsu⟩ z
      _ ≤ (2*(A+M*C)*(v-u))*Real.exp (κ*T) :=
        mul_le_mul hBbound hemax (Real.exp_pos _).le
          (mul_nonneg (by positivity) (sub_nonneg.mpr huv))
      _ = _ := by rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr huv), neg_sub]; dsimp [L]; ring
  refine ⟨L, hL, fun u hu v hv s hs hsu hsv z => ?_⟩
  rcases le_total u v with huv | hvu
  · exact hordered u v hu hv huv s hs hsu z
  · rw [abs_sub_comm, dist_comm]
    exact hordered v u hv hu hvu s hs hsv z

noncomputable def zstDysonSource (D : LinearisedData α T f) (φ : ProcessTest f T)
    (t r : ℝ) : Phase → ℝ :=
  genAct α f D.Φ r (I1.dysonSol α f D.Φ φ t r)

theorem zst_dyson_source_bounds (hf : FlatProfile α T f) (h1 : 1 < α)
    (hm : α ≤ maxSubcriticalAlpha) (D : LinearisedData α T f) (φ : ProcessTest f T)
    (hg : ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ processTimeInterval T, ∀ (g : Phase → ℝ),
      Continuous g → ∀ A : ℝ, 0 ≤ A → (∀ z, |g z| ≤ A) →
        ContDiff ℝ 1 (genAct α f D.Φ s g) ∧
        ∀ z, ‖fderiv ℝ (genAct α f D.Φ s g) z‖ ≤ M * A) :
    Nonempty (VarSupSourceBounds (zstDysonSource D φ) T) := by
  let S := I1.dysonSol α f D.Φ φ
  let H := zstDysonSource D φ
  have hα := isRieszExponent_of_le_maxSubcriticalAlpha h1 hm
  obtain ⟨M,hM,hg⟩ := hg
  obtain ⟨N,hN,hn⟩ := flat_genAct_bound_uniform hf hα D.frame
  obtain ⟨B,hB,hb⟩ := flat_dysonSol_bound hf h1 hm D.frame φ
  obtain ⟨L,hL,hl⟩ := zst_dyson_lip hf h1 hm D φ
  have hc (t : ℝ) (ht : t ∈ processTimeInterval T) (s : ℝ) (hs : s ∈ processTimeInterval T) :
      Continuous (S t s) :=
    (flat_dysonSol_continuous hf h1 hm D.frame φ).comp_continuous
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)) (fun _ => ⟨ht,hs,mem_univ _⟩)
  have hd (t : ℝ) (ht : t ∈ processTimeInterval T) (s : ℝ) (hs : s ∈ processTimeInterval T) :=
    hg s hs _ (hc t ht s hs) B hB (hb t ht s hs)
  refine ⟨⟨max M N * B,max M N * L,by positivity,by positivity,?_,
    fun t ht s hs => (hd t ht s hs).1,?_,?_⟩⟩
  · intro t ht
    exact (flat_dysonFullIntegrand_continuous hf h1 hm D.frame φ).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ h => ⟨ht,h⟩)
  · intro t ht s hs z
    have h := hn _ B hB (hb t ht s hs) s (mem_profileTimeInterval_of_mem_processTimeInterval hs) z
    rw [Real.norm_eq_abs] at h
    exact ⟨h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hB),
      ((hd t ht s hs).2 z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hB)⟩
  intro u hu v hv s hs hsu hsv z
  have hs' := mem_profileTimeInterval_of_mem_processTimeInterval hs
  let a := fun z => S u s z - S v s z
  have ha : Continuous a := (hc u hu s hs).sub (hc v hv s hs)
  have hL' : 0 ≤ L * dist u v := by positivity
  have hsub : genAct α f D.Φ s a = H u s - H v s :=
    funext (flat_genAct_sub hf hα D.frame hs' hB hB (hc u hu s hs) (hc v hv s hs)
      (hb u hu s hs) (hb v hv s hs))
  have hval := hn a _ hL' (hl u hu v hv s hs hsu hsv) s hs' z
  have hder := (hg s hs a ha _ hL' (hl u hu v hv s hs hsu hsv)).2 z
  rw [hsub,Pi.sub_apply,Real.norm_eq_abs] at hval
  have hu' : DifferentiableAt ℝ (H u s) z := (hd u hu s hs).1.differentiable (by simp) z
  have hv' : DifferentiableAt ℝ (H v s) z := (hd v hv s hs).1.differentiable (by simp) z
  rw [hsub,fderiv_sub hu' hv'] at hder
  rw [mul_assoc]
  exact ⟨hval.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hL'),
    hder.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hL')⟩


#print axioms zst_dyson_lip
#print axioms zst_dyson_source_bounds

end RieszChaos.ProofsB
