module
public import ChaosF.Section5.Proofs.CanonRowScales
public import RepulsiveChaos.Infra.Product

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory CoulombCutoff RepulsiveChaos
open scoped ENNReal

/-- A single omission test for the aggregate nonnegative absolute kernel.
The count constants are fixed before any later deletion budget. -/
theorem canon_omit_rows {α : Type} [MeasurableSpace α] (a M : ℝ) (ha : 0<a) (hM : 0<M) :
    ∃ C : ℝ,0<C ∧ ∃ m N₀ : ℕ,∀ N≥N₀,2≤N →
      ∀ (μ : Measure α) [IsProbabilityMeasure μ] (U : α → α → ℝ),
      Measurable (Function.uncurry U) →
      (∀ z z',0≤U z z' ∧ U z z'≤M*charge N/scRho N) →
      (∀ z,(N:ℝ)*(∫ z',U z z' ∂μ)≤M*scTau N*canonR N) →
      ∃ D : (Fin N → α) → Finset (Fin N),∃ G : Set (Fin N → α),
        MeasurableSet G ∧ (Measure.pi (fun _ : Fin N=>μ)) Gᶜ≤ENNReal.ofReal (Real.exp (-a*likelihoodScale N)) ∧
        ∀ Z∈G, ((D Z).card:ℝ)≤C*logScale N^m*likelihoodScale N ∧
          ∀ i,∑ j ∈ (D Z)ᶜ.erase i,U (Z i) (Z j)≤(N:ℝ)^(-1000*eta)*(scH N/muPlus (scH N) N) := by
  obtain ⟨Co,hCo,m,N₁,hO⟩ := omit_rows (α:=α) (100315*eta) a 1 0 (by norm_num [eta]) ha one_pos
  obtain ⟨N₂,hScale⟩ := canon_scale_absorb (Co*M) m (by positivity)
  refine ⟨Co,hCo,m,max N₁ N₂,?_⟩
  intro N hN h2 μ _ U hm hb hr
  let D₀ := M*(charge N/scRho N+scTau N*canonR N)
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hq : 0<charge N := inv_pos.mpr hn
  have hρ : 0<scRho N := Real.rpow_pos_of_pos hn _
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
  have hR : 0<canonR N := Real.rpow_pos_of_pos hn _
  have hD₀ : 0<D₀ := by positivity
  let V := fun z z'=>U z z'/D₀
  have hVm : Measurable (Function.uncurry V) := hm.div_const _
  have hVb (z z' : α) : 0≤V z z' ∧ V z z'≤1 := by
    refine ⟨div_nonneg (hb z z').1 hD₀.le,(div_le_one hD₀).mpr ((hb z z').2.trans ?_)⟩
    unfold D₀
    rw [mul_add,mul_div_assoc]
    exact le_add_of_nonneg_right (by positivity)
  have hVr (z : α) : (N:ℝ)*(∫ z',V z z' ∂μ)≤1*RepulsiveChaos.logScale N^0 := by
    unfold V
    rw [pow_zero,mul_one,integral_div,← mul_div_assoc,div_le_one hD₀]
    refine (hr z).trans ?_
    unfold D₀
    linarith [mul_nonneg hM.le (show 0≤charge N/scRho N by positivity)]
  obtain ⟨D,_,G,hGm,hGprob,hrows⟩ := hO N (by omega) h2 μ V hVm hVb hVr
  refine ⟨D,G,hGm,?_,?_⟩
  · simpa only [likelihoodScale] using hGprob
  · intro Z hZ
    obtain ⟨hD,hRow⟩ := hrows Z hZ
    refine ⟨by simpa [likelihoodScale,logScale,mul_comm,mul_left_comm,mul_assoc] using hD,?_⟩
    intro i
    have h := mul_le_mul_of_nonneg_left (hRow i) hD₀.le
    have he (z z' : α) : D₀*V z z'=U z z' := by unfold V; field_simp
    rw [Finset.mul_sum] at h
    simp only [he] at h
    have hs : (Finset.univ.filter (fun j=>j≠i ∧ j∉D Z))=(D Z)ᶜ.erase i := by
      ext j
      simp [Finset.mem_filter,Finset.mem_erase]
    rw [hs] at h
    refine h.trans ?_
    have hscale := (hScale N (by omega) h2).1
    unfold D₀
    exact (by simpa [logScale,mul_comm,mul_left_comm,mul_assoc] using hscale)

end ChaosF.Proofs
