module

public import ChaosF.Section7.Proofs.ArrDirectProb
public import ChaosF.Section7.Proofs.ArrDirectClose

/-! # Boundary pairs below the future visit radius -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
open scoped ENNReal

theorem arr_direct_small (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ : ℝ)
    (hκ : 0 < κ) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (b : Bool),
      n₀ ≤ N → F.Setup (L.I.from' b) P Bs T pad Cf cf N → (∃ A, L.Ok F A) →
      ∀ (X : (Fin (n+2) → Phase) → ℝ) (M : ℝ),
      arr_DFactor N (RepulsiveChaos.markLaw F.E.f (L.I.from' b)) X M →
      ∀ p, arr_DValid N F p → p.2.1 < p.1.1 →
      arr_DProb F L b κ X p M C := by
  obtain ⟨A,hA,n₁,hclose⟩ := arr_direct_close P hP Bs T pad Cf cf κ hκ
  obtain ⟨C,_,hprob⟩ := arr_probe_density P Bs T pad Cf cf
  refine ⟨A,hA,n₁,?_⟩
  intro F N L b hn h ho X M hx p hp hy
  obtain ⟨V,hv,hm,hnear⟩ := hclose F N L b hn h ho _ _ _ hp.2.2.1 hp.2.1 hp.1 hy
  obtain ⟨hz₀,hu₀,hy₀,ht⟩ := arr_dvalid_pos h.two hp
  let μ := RepulsiveChaos.markLaw F.E.f (L.I.from' b)
  haveI : IsProbabilityMeasure μ := (hprob F N _ h).2.2.2
  let W := {w : Fin (n+2) → Phase | ![w 0,w 1] ∈ V ∧ p.2.2 ≤ X w}
  have hmeas : Measurable (fun w : Fin (n+2) → Phase => ![w 0,w 1]) := by
    apply measurable_pi_iff.mpr
    intro i
    fin_cases i
    · exact measurable_pi_apply _
    · exact measurable_pi_apply _
  have hq : MeasurableSet W := (hv.preimage hmeas).inter (hx.2 _ ht).1
  have hM := hx.1
  intro k
  have hb := tcl_ref_bad_le μ W hq _ (by positivity :
    0 ≤ M/p.2.2*(A*(N:ℝ)^2*p.2.1*p.1.1^2*p.1.2^3)) (arr_factor_bound hx ht hv hm) k
  rw [show 1*(M/p.2.2*(A*(N:ℝ)^2*p.2.1*p.1.1^2*p.1.2^3)) =
    A*arr_DMass N p M by unfold arr_DMass; ring] at hb
  refine le_trans (measure_mono ?_) hb
  rintro Z ⟨f,hf,hfine⟩
  refine ⟨f,hf,?_⟩
  intro i
  obtain ⟨hf',hspeed,hpr,hx'⟩ := hfine i
  exact ⟨hnear Z _ _ hspeed hpr hf',hx'⟩

end ChaosF.Proofs
