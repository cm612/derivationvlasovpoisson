module

public import RieszChaos.ProofsB.VariantSub.FrameProfileContinuity
public import RieszChaos.ProofsB.VariantSub.AffinityMeasurable
public import RieszChaos.ProofsB.Dense.LocalGridConstruction

/-! # The canonical smooth initial ensemble and measurable true affinity -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ContDiff ENNReal

noncomputable def variantGridProfile {A R : ℝ} {u : CbSmoothProfile} {V : Set CbSmoothProfile}
    {k : ℕ→ℕ} {r : ℕ→ℝ} {d : ℝ} (G : DenseLocalGridConstruction A R u V k r d)
    (p : DenseGridParams R G.m) : profileOA (A+1) :=
  ⟨u+G.perturb p,(show cbNorm16 (u+G.perturb p)<A from G.stays _ (G.perturb_mem _)).trans (by linarith)⟩

theorem variant_grid_profile_continuous {A R : ℝ} {u : CbSmoothProfile} {V : Set CbSmoothProfile}
    {k : ℕ→ℕ} {r : ℕ→ℝ} {d : ℝ} (G : DenseLocalGridConstruction A R u V k r d) :
    Continuous (variantGridProfile G) :=
  (continuous_const.add G.continuous_perturb).subtype_mk _

noncomputable def variantFrameDatum {A K : ℝ} {χ : ℝ → ℝ} (F : VariantCommonFrame A K χ)
    {α ρ : ℕ→ℝ} (hα : ∀ N,2≤N→1<α N ∧ α N≤2) (hρ : ∀ N,2≤N→0≤ρ N)
    (S : ∀ N : ℕ,ℝ→Config N→Config N) (v : profileOA (A+1)) : VariantDatumRaw :=
  (normalizedExpDensity v,fun N=>if hN : 2≤N then
    (F.chart (hα N hN).1 (hα N hN).2 (hρ N hN) v).density else fun _=>normalizedExpDensity v,S)

@[simp] theorem variant_frame_datum_profile {A K : ℝ} {χ : ℝ → ℝ} (F : VariantCommonFrame A K χ)
    {α ρ : ℕ→ℝ} (hα : ∀ N,2≤N→1<α N ∧ α N≤2) (hρ : ∀ N,2≤N→0≤ρ N)
    (S : ∀ N : ℕ,ℝ→Config N→Config N) (v : profileOA (A+1)) {N : ℕ} (hN : 2≤N) :
    variantDatumProfile (variantFrameDatum F hα hρ S v) N=
      (F.chart (hα N hN).1 (hα N hN).2 (hρ N hN) v).density := by
  simp only [variantFrameDatum,variantDatumProfile,dite_eq_left hN]

theorem variant_frame_datum_affinity_measurable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] [SecondCountableTopology Ω]
    {A K : ℝ} {χ : ℝ → ℝ} (hχ : VariantTailCutoff χ) (F : VariantCommonFrame A K χ)
    (hStab : VariantChartStabilityBudget K)
    {α ρ : ℕ→ℝ} (hα : ∀ N,2≤N→1<α N ∧ α N≤2) (hρ : ∀ N,2≤N→0≤ρ N)
    (S : ∀ N : ℕ,ℝ→Config N→Config N) (hS : ∀ N,VariantPosteriorFlow (S N))
    (P : Ω→profileOA (A+1)) (hP : Continuous P) (t : ℝ) (N : ℕ) (choice : FixedQChoice) :
    Measurable (fun p=>ENNReal.ofReal (variantDatumAffinity (variantFrameDatum F hα hρ S (P p)) N choice t)) := by
  let f (p : Ω) := variantDatumProfile (variantFrameDatum F hα hρ S (P p)) N
  have hm (s : ℝ) : Measurable (fun q : Ω×Phase=>f q.1 s q.2) := by
    by_cases hN : 2≤N
    · simp only [f,variant_frame_datum_profile F hα hρ S _ hN]
      exact ((variant_frame_profile_continuity hχ F hStab (hα N hN).1 (hα N hN).2 (hρ N hN) s).comp
        ((hP.comp continuous_fst).prodMk continuous_snd)).measurable
    · have hZero (v : profileOA (A+1)) :
          (F.chart (by norm_num : (1:ℝ)<2) le_rfl le_rfl v).density 0=normalizedExpDensity v := by
        let Q := F.chart (by norm_num : (1:ℝ)<2) le_rfl le_rfl v
        funext z
        change normalizedExpDensity v (Q.picard.inverse 0 0 z)=_
        rw [Q.inverse_eq]
        have hClamp : CoulombCutoff.clampLE F.T 0=0 := by
          unfold CoulombCutoff.clampLE
          simp [F.T_pos.le]
        rw [hClamp,Q.flow.self]
      have hEq : (fun q : Ω×Phase=>f q.1 s q.2)=
          (fun q : Ω×Phase=>(F.chart (by norm_num : (1:ℝ)<2) le_rfl le_rfl (P q.1)).density 0 q.2) := by
        funext q
        rw [hZero]
        simp only [f,variantFrameDatum,variantDatumProfile,dite_eq_right hN]
      rw [hEq]
      exact ((variant_frame_profile_continuity hχ F hStab (by norm_num : (1:ℝ)<2) le_rfl le_rfl 0).comp
        ((hP.comp continuous_fst).prodMk continuous_snd)).measurable
  have hnon (p : Ω) (z : Phase) : 0≤f p 0 z := by
    by_cases hN : 2≤N
    · rw [show f p= (F.chart (hα N hN).1 (hα N hN).2 (hρ N hN) (P p)).density from
        variant_frame_datum_profile F hα hρ S (P p) hN]
      exact ((F.initial (P p)).2.1 _).le
    · simp only [f,variantFrameDatum,variantDatumProfile,dite_eq_right hN]
      exact ((F.initial (P p)).2.1 z).le
  have hq : Measurable (Function.uncurry (fun p=>fixedQ choice (f p) N t)) := by
    cases choice
    · exact hm t
    · exact ((hm t).const_mul _).add ((fixedW_measurable.comp measurable_snd).const_mul _)
  exact variant_affinity_measurable (hS N) t (hm 0) hq hnon

end RieszChaos.ProofsB
