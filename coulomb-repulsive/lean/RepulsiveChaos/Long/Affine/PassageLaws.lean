module
public import RepulsiveChaos.Long.Affine.PassageSlope

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open scoped ENNReal
open Classical

/-- (PB4 helper) The chain of laws of a passage (the construction of `passage_direction_bound`): `μ 0 = δ_{N(e.1)}`,
`μ (r+1) = outgoingLaw (seq r)`, `μ m = δ_{N(e.2)}`; the link `μ (r+1)` is the direction law at the time of the
centre `r`, and the chain sum of the angle costs is the sum of `angleCost` over the passage. -/
theorem passage_mu {n : ℕ} (p : StressParams) (a : StressPaths n) (H s c : ℝ) (fam : CentreFamily n)
    (i j : Fin n) (e : ℝ × ℝ) (m : ℕ) (hm2 : 2 ≤ m) (seq : Fin m → Fin fam.count)
    (hsp : ∀ r : Fin m, (fam.centre (seq r)).anchor = i ∧ (fam.centre (seq r)).companion = j ∧
      (fam.centre (seq r)).passage = e)
    (hfirst : ∀ r : Fin m, r.val = 0 → (fam.centre (seq r)).time = e.1 ∧
      (fam.centre (seq r)).previous = none)
    (hlast : ∀ r : Fin m, r.val + 1 = m → (fam.centre (seq r)).time = e.2)
    (hchain : ∀ r r' : Fin m, r'.val = r.val + 1 →
      (fam.centre (seq r)).time < (fam.centre (seq r')).time ∧
      (fam.centre (seq r')).time = min e.2 ((fam.centre (seq r)).time +
        tentHeight p a H s (fam.centre (seq r)).time i / 64) ∧
      (fam.centre (seq r')).previous = some (fam.centre (seq r)).time)
    (hlaw : ∀ q : Fin fam.count,
      (IsProbabilityMeasure (incomingLaw p a H s c (fam.centre q)) ∧
        ∀ᵐ v ∂incomingLaw p a H s c (fam.centre q), ‖v‖ = 1) ∧
      (IsProbabilityMeasure (outgoingLaw p a H s c (fam.centre q)) ∧
        ∀ᵐ v ∂outgoingLaw p a H s c (fam.centre q), ‖v‖ = 1)) :
    ∃ μ : ℕ → Measure Pos, (∀ t, IsProbabilityMeasure (μ t)) ∧ (∀ t, ∀ᵐ v ∂(μ t), ‖v‖ = 1) ∧
      μ 0 = Measure.dirac (scaledN a H e.1 i j) ∧ μ m = Measure.dirac (scaledN a H e.2 i j) ∧
      (∀ r : Fin m, ∀ t : ℕ, t = r.val + 1 → t < m →
        μ t = directionLaw p a H s (fam.centre (seq r)).time c i) ∧
      (∑ t ∈ Finset.range m, ∫ v, ∫ w, crossNorm v w ∂(μ (t+1)) ∂(μ t)) =
        ∑ r : Fin m, angleCost p a H s c (fam.centre (seq r)) := by
  set x0 := scaledN a H e.1 i j with hx0def
  set x1 := scaledN a H e.2 i j with hx1def
  let μ : ℕ → Measure Pos := fun t =>
    if t = 0 then Measure.dirac x0
    else if h : t - 1 < m then outgoingLaw p a H s c (fam.centre (seq ⟨t - 1, h⟩))
    else Measure.dirac x1
  have hin0 : ∀ r : Fin m, r.val = 0 →
      incomingLaw p a H s c (fam.centre (seq r)) = Measure.dirac x0 := by
    intro r hr
    obtain ⟨_, hr2⟩ := hfirst r hr
    obtain ⟨ha, hco, hpa⟩ := hsp r
    simp only [incomingLaw, hr2, hpa, ha, hco, hx0def]
  have hlink : ∀ r r' : Fin m, r'.val = r.val + 1 →
      incomingLaw p a H s c (fam.centre (seq r')) = outgoingLaw p a H s c (fam.centre (seq r)) := by
    intro r r' hrr
    obtain ⟨ht, hten, hprev⟩ := hchain r r' hrr
    obtain ⟨ha, hco, hpa⟩ := hsp r
    obtain ⟨ha', hco', hpa'⟩ := hsp r'
    have hlt : (fam.centre (seq r)).time ≠ e.2 := by
      have h2 : (fam.centre (seq r')).time ≤ e.2 := by
        have := min_le_left e.2 ((fam.centre (seq r)).time + tentHeight p a H s (fam.centre (seq r)).time i / 64)
        rw [← hten] at this
        exact this
      exact ne_of_lt (by linarith [ht])
    simp only [incomingLaw, outgoingLaw, hprev, hlt, ite_false, ha, ha', hco, hco', hpa, hpa']
  have hμ0 : μ 0 = Measure.dirac x0 := if_pos rfl
  have hμsucc : ∀ t (h : t < m), μ (t+1) = outgoingLaw p a H s c (fam.centre (seq ⟨t, h⟩)) := by
    intro t h
    have h' : t + 1 - 1 < m := by omega
    simp only [μ, Nat.add_one_ne_zero, ite_false, dif_pos h']
    rw [show (⟨t + 1 - 1, h'⟩ : Fin m) = ⟨t, h⟩ from Fin.ext (by simp)]
  have hμin : ∀ t (h : t < m), μ t = incomingLaw p a H s c (fam.centre (seq ⟨t, h⟩)) := by
    intro t h
    cases t with
    | zero => rw [hμ0, hin0 ⟨0, h⟩ rfl]
    | succ t' =>
      rw [hμsucc t' (by omega), hlink ⟨t', by omega⟩ ⟨t' + 1, h⟩ rfl]
  have hμm : μ m = Measure.dirac x1 := by
    have h1 := hμsucc (m - 1) (by omega)
    rw [show m - 1 + 1 = m by omega] at h1
    rw [h1]
    have hl := hlast ⟨m - 1, by omega⟩ (by simp; omega)
    obtain ⟨ha, hco, hpa⟩ := hsp ⟨m - 1, by omega⟩
    simp only [outgoingLaw, hl, ite_true, ha, hco, hpa, hx1def]
  have hx0 : ‖x0‖ = 1 := by
    have h := (hlaw (seq ⟨0, by omega⟩)).1.2
    rw [hin0 ⟨0, by omega⟩ rfl, ae_dirac_eq, Filter.eventually_pure] at h
    exact h
  have hx1 : ‖x1‖ = 1 := by
    have h := (hlaw (seq ⟨m - 1, by omega⟩)).2.2
    have hl := hlast ⟨m - 1, by omega⟩ (by simp; omega)
    obtain ⟨ha, hco, hpa⟩ := hsp ⟨m - 1, by omega⟩
    simp only [outgoingLaw, hl, ite_true, ha, hco, hpa, hx1def] at h
    rw [ae_dirac_eq, Filter.eventually_pure] at h
    exact h
  have hPu : ∀ t, IsProbabilityMeasure (μ t) ∧ ∀ᵐ v ∂(μ t), ‖v‖ = 1 := by
    intro t
    by_cases ht : t = 0
    · subst ht
      rw [hμ0, ae_dirac_eq, Filter.eventually_pure]
      exact ⟨inferInstance, hx0⟩
    · by_cases htm : t - 1 < m
      · have hμt : μ t = outgoingLaw p a H s c (fam.centre (seq ⟨t - 1, htm⟩)) := by
          simp only [μ, ht, ite_false, dif_pos htm]
        rw [hμt]
        exact (hlaw (seq ⟨t - 1, htm⟩)).2
      · have hμt : μ t = Measure.dirac x1 := by
          simp only [μ, ht, ite_false, dif_neg htm]
        rw [hμt, ae_dirac_eq, Filter.eventually_pure]
        exact ⟨inferInstance, hx1⟩
  have hstep : ∑ t ∈ Finset.range m, ∫ v, ∫ w, crossNorm v w ∂(μ (t+1)) ∂(μ t) =
      ∑ r : Fin m, angleCost p a H s c (fam.centre (seq r)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun t => ∫ v, ∫ w, crossNorm v w ∂(μ (t+1)) ∂(μ t)) m]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [hμsucc r.val r.isLt, hμin r.val r.isLt]
    rfl
  have hlinks : ∀ r : Fin m, ∀ t : ℕ, t = r.val + 1 → t < m →
      μ t = directionLaw p a H s (fam.centre (seq r)).time c i := by
    intro r t ht htm
    subst ht
    rw [hμsucc r.val r.isLt]
    obtain ⟨ha, hco, hpa⟩ := hsp r
    have hr' : (⟨r.val + 1, htm⟩ : Fin m).val = r.val + 1 := rfl
    have hlt : (fam.centre (seq r)).time ≠ e.2 := by
      have h2 := (hchain r ⟨r.val + 1, htm⟩ rfl).2.1
      have h3 := (hchain r ⟨r.val + 1, htm⟩ rfl).1
      have h4 : (fam.centre (seq ⟨r.val + 1, htm⟩)).time ≤ e.2 := by
        rw [h2]; exact min_le_left _ _
      exact ne_of_lt (lt_of_lt_of_le h3 (h4))
    simp only [outgoingLaw, hlt, ite_false, ha, hco, hpa]
  refine ⟨μ, fun t => (hPu t).1, fun t => (hPu t).2, hμ0, hμm, hlinks, hstep⟩

end RepulsiveChaos
