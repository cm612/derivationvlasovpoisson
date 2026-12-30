module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section4.StepDefs
public import ChaosF.Section4.Proofs.FreeFlight
public import ChaosF.Section4.Proofs.FreeForestTail
public import ChaosF.Section6.Proofs.CoarseScales

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

theorem free_encounter_prob {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    (U h r : ℝ) (hU : 1 ≤ U) (hr : 0 < r) (hrh : r ≤ h) (z : Phase) :
    (RepulsiveChaos.markLaw f t) {z' | freeEncounter U r (-h) h z z'} ≤
      ENNReal.ofReal (80*coarseMassK C c*U*h*r^2) := by
  have hh : 0 < h := hr.trans_le hrh
  have hU' : 0 < U := by linarith
  let x := z.1+(-h)•z.2
  have hsub : {z' | freeEncounter U r (-h) h z z'} ⊆
      {z' | ‖z.2-z'.2‖ ≤ 2*U ∧
      ∃ u∈Icc (-h) (-h+2*h), ‖(x+(u-(-h))•z.2)-(z'.1+u•z'.2)‖ ≤ r} := by
    rintro z' ⟨hz,hz',u,hu,hx⟩
    refine ⟨(norm_sub_le _ _).trans (by linarith),u,⟨hu.1,by linarith [hu.2]⟩,?_⟩
    have he : x+(u-(-h))•z.2 = z.1+u•z.2 := by
      unfold x
      rw [sub_smul]
      abel
    rwa [he]
  refine (measure_mono hsub).trans ((free_visit_bound hf ht x z.2 (-h) (2*h) r (2*U) (by positivity) hr (by positivity)).trans ?_)
  apply ENNReal.ofReal_le_ofReal
  have hM := coarseMassK_nonneg C c hf.C_pos.le
  have hprod : r^3 ≤ U*h*r^2 := by
    calc
      _ = r*r^2 := by ring
      _ ≤ h*r^2 := mul_le_mul_of_nonneg_right hrh (by positivity)
      _ ≤ U*h*r^2 := mul_le_mul_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_right hU hh.le) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hprod (show 0 ≤ 16*coarseMassK C c by positivity)]

set_option maxHeartbeats 600000 in
/-- Frozen free_groups with the graph definition expanded, so that no
open theorem in StepNodes is imported by the proof module. -/
theorem free_groups_proof (T pad Cf cf a c₀ : ℝ) (ha : 0 < a) (hc₀ : 0 < c₀) :
    ∃ m₁ N₀ : ℕ, ∀ f, BaseData T pad Cf cf f → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t ∈ Icc 0 T, ∀ h r : ℝ, 0 < r → r ≤ h → h ≤ 1 → N*h*r^2 ≤ (N:ℝ)^(-c₀) →
      ∃ G : Set (Config N), SampleGood a 1 (productLaw f t N) G ∧ ∀ Z∈G,
        ((univ.filter fun i => m₁ < (univ.filter fun j =>
          (SimpleGraph.fromRel fun i j => freeEncounter (logScale N^2) r (-h) h (Z i) (Z j)).Reachable i j).card).card:ℝ) ≤ likelihoodScale N := by
  classical
  by_cases hCf : 0 < Cf
  swap
  · exact ⟨0,0,fun f hf => (hCf hf.C_pos).elim⟩
  let b := 1+c₀/2
  let c := 1+c₀/4
  have hb : 0 < b := by unfold b; positivity
  have hc : 1 < c := by unfold c; linarith
  obtain ⟨m,hm⟩ := exists_nat_ge (4*b/c₀)
  have hm' : c ≤ b*(1-1/(m+1:ℝ)) := by
    have h₁ : 4*b ≤ c₀*(m+1:ℝ) := by
      have h' := (div_le_iff₀ hc₀).mp hm
      nlinarith
    rw [mul_sub,mul_one,mul_one_div]
    have h₂ : b/(m+1:ℝ) ≤ c₀/4 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    unfold b c at *
    linarith
  obtain ⟨N₁,htail⟩ := free_forest_tail (α:=Phase) a b c ha hb hc m hm'
  let M := coarseMassK Cf cf
  have hM : 0 ≤ M := coarseMassK_nonneg Cf cf hCf.le
  obtain ⟨N₂,hsmall⟩ := RepulsiveChaos.polylog_le_rpow (c₀/2) (80*M) (half_pos hc₀) 2 (by positivity)
  refine ⟨m,max N₁ N₂,?_⟩
  intro f hf N hN hN2 t ht h r hr hrh hh hscale
  let μ := RepulsiveChaos.markLaw f t
  have ht' := dns_stop_padded hf.toDensData ht
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts hf.toDensData t ht').1
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1≤N by omega)
  have ⟨_,_,_,_,_,_,_,_,_,_,_,hlog,_⟩ := coarse_scale_bounds N hN2
  let U := logScale N^2
  have hU : 1 ≤ U := one_le_pow₀ hlog
  have hscale' : h*r^2 ≤ (N:ℝ)^(-1-c₀) := by
    calc
      h*r^2 ≤ (N:ℝ)^(-c₀)/(N:ℝ) := (le_div_iff₀ hn).mpr (by nlinarith)
      _ = _ := by
        nth_rw 2 [←Real.rpow_one (N:ℝ)]
        rw [←Real.rpow_sub hn]
        congr 1; ring
  have hmean (z : Phase) : μ {z' | freeEncounter U r (-h) h z z'} ≤ ENNReal.ofReal ((N:ℝ)^(-b)) := by
    refine (free_encounter_prob hf ht' U h r hU hr hrh z).trans (ENNReal.ofReal_le_ofReal ?_)
    have hbound := hsmall N (by omega)
    calc
      _ = (80*M*U)*(h*r^2) := by unfold M; ring
      _ ≤ (N:ℝ)^(c₀/2)*(N:ℝ)^(-1-c₀) := mul_le_mul hbound hscale' (mul_nonneg (hr.trans_le hrh).le (sq_nonneg r)) (by positivity)
      _ = _ := by rw [←Real.rpow_add hn]; congr 1; unfold b; ring
  obtain ⟨G,hG,hGc,hZ⟩ := htail N (by omega) hN2 μ (freeEncounter U r (-h) h)
    (free_encounter_meas U r (-h) h) (free_encounter_symm U r (-h) h) hmean
  refine ⟨G,⟨hG,?_⟩,?_⟩
  · change (Measure.pi fun _ : Fin N => μ) Gᶜ ≤ _
    simpa only [one_mul] using hGc
  intro Z hGZ
  simpa only [coarseGraphComp,U] using hZ Z hGZ
end ChaosF.Proofs
