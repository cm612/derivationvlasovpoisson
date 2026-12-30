module

public import RieszChaos.ProofsB.InfoData.PerturbCompleteExistence

/-! # Smooth truncations gain all phase orders on the same short physical clock -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory CoulombCutoff
open scoped ContDiff

theorem fixed_oscillatory_smooth_upgrade {T L : ℝ} {g : Phase→ℝ} {f : ℝ→Phase→ℝ}
    {S : ∀ N : ℕ,ℝ→Config N→Config N} (hData : FixedDatumCore T (g,f,S))
    (hL : 1≤L) (B : Phase→ℝ) (hg : g=w1PerturbDatum L B (fun _ _=>0) (0:ParameterSpace 0))
    (hInp : ∀ n≥6,∃ C : ℕ→ℝ,
      W1PerturbInput n 2 0 ((2:ℝ)^(-(n+25:ℝ))) C B (fun _ _=>0))
    (φ : ℝ→ℝ→Phase→Phase) (hφ : IsVlasovCharacteristic 1 f φ)
    (hTrans : ∀ t∈fixedTimeInterval T,∀ z,f t z=g (φ 0 t z))
    (hPos : ∀ t z,0<f t z) (hMass : ∀ t,∫ z,f t z=1)
    (hGc : Continuous (fun p : ℝ×Pos=>selfField 1 f p.1 p.2))
    (hGd : ∀ t,Differentiable ℝ (selfField 1 f t))
    (hDG : Continuous (fun p : ℝ×Pos=>fderiv ℝ (selfField 1 f p.1) p.2))
    (hFields : ∃ K : ℝ,0<K ∧ ∀ t x,|spatialDensity f t x|≤K ∧
      ‖rieszField 2 f t x‖≤K ∧ ‖fderiv ℝ (rieszField 2 f t) x‖≤K*L) :
    IsSmoothFixedDatum T (g,f,S) := by
  have hT := hData.hT
  have h0 : f 0=g := hData.initial_eq
  have H (n : ℕ) (hn : 6≤n) :=
    let C := (hInp n hn).choose
    w1_phase_bootstrap n C L T hL hT 2 0 ((2:ℝ)^(-(n+25:ℝ))) B (fun _ _=>0) (hInp n hn).choose_spec
      0 (fun i=>Fin.elim0 i) f φ (h0.trans hg) hData.classical hφ
      (fun t ht z=>by rw [hTrans t ht z,hg]) hPos hMass hGc hGd hDG hFields
  have hCd (t : ℝ) (ht : t∈fixedTimeInterval T) : ContDiff ℝ ∞ (f t) := by
    rw [contDiff_infty]
    intro n
    let d := max 6 n
    exact ((H d (le_max_left _ _)).1 t ht).of_le (by exact_mod_cast (le_max_right 6 n))
  refine ⟨hData,?_,hCd,?_⟩
  · exact h0 ▸ hCd 0 ⟨le_rfl,hT.le⟩
  · intro j k
    let d := max 6 j
    exact (H d (le_max_left _ _)).2.1 j (le_max_right _ _) k

end RieszChaos.ProofsB
