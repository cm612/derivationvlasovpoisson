module

public import ChaosF.Section7.Proofs.SignedIncrOffsets
public import ChaosF.Section7.Proofs.SignedIncrRawSuffixRows
public import ChaosF.Section7.Proofs.SignedIncrNormalizedDerivative
public import ChaosF.Section6.Proofs.XvalMeas

@[expose] public section
namespace ChaosF.S7
open Set Metric MeasureTheory S6 ChaosF.Proofs

/-- Identify the raw left array with the one-coordinate probe used
by the suffix-derivative estimates, including outside the unit ball. -/
theorem signed_incr_raw_left_probe {N n : ℕ} (Zh : Config N)
    (M : Fin n → Fin N × Fin N) (ξ : Fin N → Pos) (C : Finset (Fin n))
    (ω : Fin n → Pos × Pos) (e : Fin n) (x y : Pos) :
    signedIncrRawLeft Zh M ξ C ω e x y =
      signedIncrRawProbe Zh (freeze M C e (glue M ξ (Function.update ω e (0,y)))) (M e).1 x := by
  funext k
  by_cases hk : k=(M e).1
  · subst k
    simp [signedIncrRawLeft,signedIncrRawProbe,shift]
  · simp [signedIncrRawLeft,signedIncrRawProbe,shift,Function.update_of_ne hk]

/-- Subtracting the fixed right endpoint leaves the normalized raw
geometry exactly unchanged. -/
theorem signed_incr_probe_sub_geometry (Z : Pos → Pos) (u : Pos) (R : ℝ) (hR : 0<R)
    (hd : ∀ x ∈ ball (0:Pos) 3, DifferentiableAt ℝ (frozenNormalize R Z) x)
    (hn : ∀ x ∈ ball (0:Pos) 3,
      ‖fderiv ℝ (frozenNormalize R Z) x-ContinuousLinearMap.id ℝ Pos‖ ≤ 1/8) :
    let Y := fun x => Z x-u
    (∀ x ∈ ball (0:Pos) 3, DifferentiableAt ℝ Y x) ∧
    (∀ x ∈ ball (0:Pos) 3,
      ‖fderiv ℝ (frozenNormalize R Y) x-ContinuousLinearMap.id ℝ Pos‖ ≤ 1/8) := by
  dsimp only
  have eq₁ : frozenNormalize R (fun x => Z x-u) = frozenNormalize R Z := by
    funext x
    simp only [frozenNormalize]
    congr 1
    abel
  refine ⟨fun x hx => ?_,by rw [eq₁]; exact hn⟩
  have eq₂ : (fun x => Z x-u) = fun x => Z 0+(-R) • frozenNormalize R Z x-u := by
    funext x
    rw [←frozen_normalize_unnormalize R hR.ne' Z x]
  rw [eq₂]
  exact ((hd x hx).const_smul (-R) |>.const_add (Z 0)).sub_const _

/-- The unguarded left predictor, with a fixed partner coordinate,
is measurable in its free offset. -/
theorem signed_incr_raw_left_measurable {F : Pred} {N n : ℕ} (s : ℝ) (Zh : Config N)
    (M : Fin n → Fin N × Fin N) (ξ : Fin N → Pos) (C : Finset (Fin n))
    (ω : Fin n → Pos × Pos) (e : Fin n) (v : Pos)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (t : ℝ) (ht : t∈Icc s F.θ) :
    Measurable (fun x => (F.path s (frozenRawArray Zh M ξ C ω e x) (M e).1 t+
      F.corr s (frozenRawArray Zh M ξ C ω e x) (M e).1 (M e).2 t).1-v) := by
  have harr : Measurable (fun x => frozenRawArray Zh M ξ C ω e x) := by
    have he : (fun x => frozenRawArray Zh M ξ C ω e x) =
        signedIncrRawProbe Zh (freeze M C e (glue M ξ (Function.update ω e (0,0)))) (M e).1 := by
      funext x
      exact signed_incr_raw_left_probe Zh M ξ C ω e x 0
    rw [he]
    exact (signed_incr_raw_probe_continuous _ _ _).measurable
  let p : Pos → Config N × ℝ := fun x => (frozenRawArray Zh M ξ C ω e x,t)
  have hm : Measurable p := harr.prodMk measurable_const
  have ht' : t∈Icc 0 F.E.T := ⟨h.ok.start.trans (h.mem.1.trans ht.1),ht.2.trans h.ok.stop⟩
  have hh := (((xv_path_meas s (M e).1 P Bs T pad Cf cf h).comp hm).add
    ((xv_corr_meas s (M e).1 (M e).2 P Bs T pad Cf cf h).comp hm)).fst.sub (measurable_const (a := v))
  have he : (fun x => (xvPath (F := F) s (M e).1 (p x) +
      xvCorr (F := F) s (M e).1 (M e).2 (p x)).1-v) =
      fun x => (F.path s (frozenRawArray Zh M ξ C ω e x) (M e).1 t+
        F.corr s (frozenRawArray Zh M ξ C ω e x) (M e).1 (M e).2 t).1-v := by
    funext x
    have htime : (p x).2 ∈ Icc 0 F.E.T := ht'
    have htime' : (p x).2 ∈ Icc s F.θ := ht
    rw [xv_path_eq _ _ _ htime,xv_corr_eq _ _ _ _ P Bs T pad Cf cf h htime']
  rw [←he]
  exact hh

end ChaosF.S7
