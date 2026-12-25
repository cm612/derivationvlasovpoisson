module
public import ChaosF.Section7.Proofs.SignedIncrSegmentCapAssembly
public import ChaosF.Section7.Proofs.SignedIncrFineSegment

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6
open scoped ENNReal RealInnerProductSpace

/-- The fine force on a monotone shifted segment has a pointwise
increment cap proportional to the displacement, with two inverse
powers of the core radius. -/
theorem signed_incr_fine_time_cap (Bs : ℕ → ℝ) {ζ : ℝ → ℝ} (hζ : Cutoff ζ) :
    ∃ C : ℝ, 0<C ∧ ∀ {F : Pred} {N : ℕ}, F.E.ζ=ζ →
    ∀ (hε : 0 < F.E.ε N) (hρ : F.E.ε N ≤ scRho N),
    IsSmoothed Bs (F.E.K N) (scRho N) F.Kt →
    ∀ (a b w B A : ℝ), 0<w → 0≤B → 0≤A →
    ∀ (Y Q V : ℝ → Pos) (e : Pos), ‖e‖=1 →
    (∀ t, ‖Q t‖≤B) → (∀ t, ‖V t‖≤A*w) →
    (∀ θ∈Icc (0:ℝ) 1, ∃ g' : ℝ → ℝ,
      (∀ t∈Icc a b, HasDerivAt (fun u => inner ℝ e (Y u+θ • Q u)) (g' t) t) ∧
      ∀ t∈Icc a b, w≤g' t) →
    let K := fineK F.E F.Kt N
    (IntegrableOn (fun t => inner ℝ (K (Y t+Q t)-K (Y t)) (V t)) (Icc a b)) →
    (∀ t, IntegrableOn (fun θ => ‖fderiv ℝ K (Y t+θ • Q t) (Q t)‖) (Icc (0:ℝ) 1)) →
    (AEMeasurable (fun p : ℝ×ℝ => ENNReal.ofReal ‖fderiv ℝ K (Y p.1+p.2 • Q p.1)‖)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc (0:ℝ) 1)))) →
    |charge N*(∫ t in Icc a b, inner ℝ (K (Y t+Q t)-K (Y t)) (V t))| ≤
      C*A*(charge N/(F.E.ε N)^2)*B := by
  obtain ⟨C,hC,hcap⟩ := signed_incr_derivative_cap Bs hζ
  refine ⟨C,hC,?_⟩
  intro F N hζ' hε hρ hsm a b w B A hw hB hA Y Q V e he hQ hV hproj
  let K := fineK F.E F.Kt N
  let ε := F.E.ε N
  dsimp only
  intro hInt hNorm hMeas
  have hcut : Cutoff F.E.ζ := hζ'.symm ▸ hζ
  have hbound (x : Pos) : ‖fderiv ℝ F.Kt x‖ ≤ Bs 1*((scRho N+‖x‖)^3)⁻¹ := by
    have hh := hsm.bounds 1 x
    simp only [norm_iteratedFDeriv_one,Nat.cast_one] at hh
    norm_num at hh
    exact hh
  have hJ : 0 ≤ C/(w*ε^2) := by positivity
  have hseg (t : ℝ) : K (Y t+Q t)-K (Y t) =
      ∫ θ in Icc (0:ℝ) 1, fderiv ℝ K (Y t+θ • Q t) (Q t) := by
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le zero_le_one]
    exact signed_incr_fine_segment hcut hε hρ hsm (Y t) (Q t)
  have hJθ (θ : ℝ) (hθ : θ∈Icc (0:ℝ) 1) :
      (∫⁻ t in Icc a b, ENNReal.ofReal ‖fderiv ℝ K (Y t+θ • Q t)‖) ≤ ENNReal.ofReal (C/(w*ε^2)) := by
    obtain ⟨g',hg',hg₀⟩ := hproj θ hθ
    have hh := hcap ε (scRho N) hε hρ F.Kt hsm.smooth hbound
      (fun t => Y t+θ • Q t) e he a b w hw g' hg' hg₀
    rw [←hζ'] at hh
    exact hh
  have hh := signed_incr_segment_cap_assembly (volume.restrict (Icc a b))
    Y Q V (fun t => K (Y t+Q t)-K (Y t)) K B (A*w) (C/(w*ε^2))
    hB (by positivity) hJ hQ hV hseg hInt hNorm hMeas hJθ
  have hq : 0≤charge N := by unfold charge; positivity
  rw [abs_mul,abs_of_nonneg hq]
  refine (mul_le_mul_of_nonneg_left hh hq).trans_eq ?_
  change charge N*(A*w*B*(C/(w*ε^2))) = C*A*(charge N/ε^2)*B
  field_simp [hw.ne',hε.ne']
  <;> ring

end ChaosF.S7
