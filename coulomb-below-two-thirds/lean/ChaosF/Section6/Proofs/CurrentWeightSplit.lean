module
public import ChaosF.Section6.Proofs.CurrentInputs
public import ChaosF.Section6.Proofs.PairCap
public import ChaosF.Section4.Proofs.FrameFineCanonicalCompare
public import ChaosF.Gen.EnvVel
public import ChaosF.Section6.Proofs.VelBridge

@[expose] public section
namespace ChaosF.Proofs
open Finset Set Classical MeasureTheory ChaosF.S6 ChaosF.S7
open scoped RealInnerProductSpace

theorem current_workAt_swap {N : ℕ} (F : Pred) (s : ℝ) (Z : Config N)
    {Bs : ℕ→ℝ} (hsm : IsSmoothed Bs (F.E.K N) (scRho N) F.Kt)
    (J : Set ℝ) (i j : Fin N) (x y : ℝ→Pos) (hy : ∀ t,y t = -x t) :
    F.workAt s Z x J i j=F.workAt s Z y J j i := by
  have hc (t : ℝ) : F.coef s Z j i t = -F.coef s Z i j t := by
    simp only [Pred.coef_eq_vel]
    have hv : ‖(F.rel s Z j i F.α).2‖ = ‖(F.rel s Z i j F.α).2‖ := by
      simp only [Pred.rel,Prod.snd_sub]
      exact norm_sub_rev _ _
    rw [hv,←smul_neg,neg_sub]
  unfold Pred.workAt
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ (fun t=>by
    change inner ℝ (fineK F.E F.Kt N (x t)) (F.coef s Z i j t) =
      inner ℝ (fineK F.E F.Kt N (y t)) (F.coef s Z j i t)
    rw [hy,hc,cap_fine_odd hsm,inner_neg_left,inner_neg_right,neg_neg])

/-- The difference used in the protected signed test is symmetric. -/
theorem current_signed_symm {N : ℕ} (F : Pred) (L : Restart N)
    (χ : ℝ→ℝ) (Zh Z : Config N) {Bs : ℕ→ℝ}
    (hsm : IsSmoothed Bs (F.E.K N) (scRho N) F.Kt) (i j : Fin N) :
    currentSignedWeight F L χ Zh Z i j=currentSignedWeight F L χ Zh Z j i := by
  unfold currentSignedWeight
  congr 1
  · apply current_workAt_swap F L.I.a Z hsm _ i j
    intro t
    unfold ycur Pred.rel
    simp only [Prod.fst_sub]
    abel
  · apply current_workAt_swap F L.I.a Z hsm _ i j
    intro t
    simp only [Pred.rel,Prod.fst_sub,neg_sub]

noncomputable def currentRaw (F : Pred) {N : ℕ} (s : ℝ) (Z : Config N) (i j : Fin N) (t : ℝ) : ℝ :=
  inner ℝ (fineK F.E F.Kt N (F.rel s Z i j t).1)
    (F.E.s t (F.path s Z i t)-F.E.s t (F.path s Z j t))

noncomputable def currentVlasovWeight {N : ℕ} (F : Pred) (L : Restart N) (Z : Config N) (i j : Fin N) : ℝ :=
  F.workAt L.I.a Z (fun t=>(F.rel L.I.a Z i j t).1) (Icc L.I.a L.I.b) i j

noncomputable def currentFullWeight {N : ℕ} (F : Pred) (L : Restart N) (Z : Config N) (i j : Fin N) : ℝ :=
  charge N * ∫ t in L.I.a..L.I.b,currentRaw F L.I.a Z i j t

noncomputable def currentSlowWeight {N : ℕ} (F : Pred) (L : Restart N) (Z : Config N) (i j : Fin N) : ℝ :=
  charge N * ∫ t in L.I.a..L.I.b,(1-F.P.ω (‖(F.rel L.I.a Z i j F.α).2‖/scBf N)) *
    currentRaw F L.I.a Z i j t

theorem current_reference_split {N : ℕ} (F : Pred) (L : Restart N) (Z : Config N)
    (i j : Fin N) (hab : L.I.a≤L.I.b)
    (hraw : IntervalIntegrable (currentRaw F L.I.a Z i j) volume L.I.a L.I.b) :
    currentFullWeight F L Z i j=currentVlasovWeight F L Z i j+currentSlowWeight F L Z i j := by
  let w := F.P.ω (‖(F.rel L.I.a Z i j F.α).2‖/scBf N)
  have hfast : IntervalIntegrable (fun t=>w*currentRaw F L.I.a Z i j t) volume L.I.a L.I.b := hraw.const_mul w
  have hslow : IntervalIntegrable (fun t=>(1-w)*currentRaw F L.I.a Z i j t) volume L.I.a L.I.b := hraw.const_mul (1-w)
  have hf : currentVlasovWeight F L Z i j=charge N*∫ t in L.I.a..L.I.b,w*currentRaw F L.I.a Z i j t := by
    unfold currentVlasovWeight Pred.workAt
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hab]
    congr 1
    apply intervalIntegral.integral_congr (fun t _=>?_ )
    simp only [Pred.coef_eq_vel,real_inner_smul_right,currentRaw,w]
  rw [hf]
  unfold currentFullWeight currentSlowWeight
  change charge N*(∫ t in L.I.a..L.I.b,currentRaw F L.I.a Z i j t)=
    charge N*(∫ t in L.I.a..L.I.b,w*currentRaw F L.I.a Z i j t)+
    charge N*(∫ t in L.I.a..L.I.b,(1-w)*currentRaw F L.I.a Z i j t)
  rw [←mul_add,←intervalIntegral.integral_add hfast hslow]
  congr 1
  apply intervalIntegral.integral_congr (fun t _=>?_ )
  ring

/-- The absolute slow-pair test is inherited on any sublist of its
retained receivers. -/
theorem current_slow_restrict {N : ℕ} (F : Pred) (L : Restart N) (Z : Config N)
    (B R : Finset (Fin N)) (hB : B⊆R) (e : ℝ)
    (hab : L.I.a≤L.I.b)
    (hraw : ∀ i j,IntervalIntegrable (currentRaw F L.I.a Z i j) volume L.I.a L.I.b)
    (hslow : ∑ i∈R,∑ j∈R.erase i,|currentSlowWeight F L Z i j|≤e) :
    |frameFinePairs B (currentFullWeight F L Z)-frameFinePairs B (currentVlasovWeight F L Z)|≤e := by
  rw [frame_fine_pairs_sub]
  have he : (fun i j=>currentFullWeight F L Z i j-currentVlasovWeight F L Z i j)=currentSlowWeight F L Z := by
    funext i j
    rw [current_reference_split F L Z i j hab (hraw i j)]
    ring
  rw [he]
  exact (frame_fine_pairs_abs_mono R B hB _).trans hslow

end ChaosF.Proofs
