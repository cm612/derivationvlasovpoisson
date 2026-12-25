module
public import RepulsiveChaos.Long.Affine.Chain

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open scoped ENNReal
open Classical

/-- (PB5) Passage direction budget: for a clean long retained passage `(i,j,e)` the sine distance of the
end directions is bounded by the sum of the angle costs of its centres (constant `1`). Proof: the chain of
laws along the passage (`incomingLaw`/`outgoingLaw` of consecutive centres coincide, the first incoming law
is `δ_{N(e.1)}` and the last outgoing law is `δ_{N(e.2)}`) with the triangle inequality for `crossNorm`
(`crossNorm_chain_w`). -/
theorem passage_direction_bound (D Delta sigma B c : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ (H s rho : ℝ), LongData p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ObservationLower p a H s c fam →
    ∀ (i j : Fin n) (e : ℝ × ℝ), i < j → retainedExcursion a H s rho i j e →
      longPassage p a H s i e → cleanLong p a H s i j e →
      excursionDirection a H i j e ≤
        ∑ q ∈ Finset.univ.filter (fun q => samePassage (fam.centre q) i j e),
          angleCost p a H s c (fam.centre q) := by
  obtain ⟨N₀, hN⟩ := centre_laws_w D Delta sigma B c hD hDelta hσ hσ' hB hc
  refine ⟨N₀, fun {n} p a hfix hN0 full H s rho hLD fam hfam hobs i j e hij hret hlp hcl => ?_⟩
  obtain ⟨m, hm2, seq, hinj, hcover, hfirst, hlast, hchain⟩ := hfam.2.2 i j e hij hret hlp hcl
  have hlaw := hN p a hfix hN0 full H s rho hLD fam hfam hobs
  have hsp : ∀ r : Fin m, (fam.centre (seq r)).anchor = i ∧ (fam.centre (seq r)).companion = j ∧
      (fam.centre (seq r)).passage = e := fun r => (hcover (seq r)).2 ⟨r, rfl⟩
  set x0 := scaledN a H e.1 i j with hx0def
  set x1 := scaledN a H e.2 i j with hx1def
  let μ : ℕ → Measure Pos := fun t =>
    if t = 0 then Measure.dirac x0
    else if h : t - 1 < m then outgoingLaw p a H s c (fam.centre (seq ⟨t - 1, h⟩))
    else Measure.dirac x1
  -- incoming law of the first centre
  have hin0 : ∀ r : Fin m, r.val = 0 →
      incomingLaw p a H s c (fam.centre (seq r)) = Measure.dirac x0 := by
    intro r hr
    obtain ⟨_, hr2⟩ := hfirst r hr
    obtain ⟨ha, hco, hpa⟩ := hsp r
    simp only [incomingLaw, hr2, hpa, ha, hco, hx0def]
  -- the passage centres chain: outgoing law of one is the incoming law of the next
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
      exact ne_of_lt (by linarith)
    simp only [incomingLaw, outgoingLaw, hprev, hlt, ite_false, ha, ha', hco, hco', hpa, hpa']
  -- the chain of laws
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
  -- unit norms and probability for each law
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
  -- the chain sum equals the sum of angle costs over the passage
  have hstep : ∑ t ∈ Finset.range m, ∫ v, ∫ w, crossNorm v w ∂(μ (t+1)) ∂(μ t) =
      ∑ r : Fin m, angleCost p a H s c (fam.centre (seq r)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun t => ∫ v, ∫ w, crossNorm v w ∂(μ (t+1)) ∂(μ t)) m]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [hμsucc r.val r.isLt, hμin r.val r.isLt]
    rfl
  have hfilt : ∑ q ∈ Finset.univ.filter (fun q => samePassage (fam.centre q) i j e),
      angleCost p a H s c (fam.centre q) =
      ∑ r : Fin m, angleCost p a H s c (fam.centre (seq r)) := by
    symm
    apply Finset.sum_bij (fun r _ => seq r)
    · intro r _
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨(hsp r).1, (hsp r).2.1, (hsp r).2.2⟩⟩
    · intro a1 _ a2 _ h
      exact hinj h
    · intro q hq
      obtain ⟨r, hr⟩ := (hcover q).1 (Finset.mem_filter.1 hq).2
      exact ⟨r, Finset.mem_univ _, hr⟩
    · intro r _
      rfl
  have hmain := @crossNorm_chain_w _ m μ (fun t => (hPu t).1) x0 x1 hx0 (fun t => (hPu t).2) hμ0 hμm
  calc excursionDirection a H i j e = crossNorm x0 x1 := rfl
    _ ≤ ∑ t ∈ Finset.range m, ∫ v, ∫ w, crossNorm v w ∂(μ (t+1)) ∂(μ t) := hmain
    _ = ∑ r : Fin m, angleCost p a H s c (fam.centre (seq r)) := hstep
    _ = _ := hfilt.symm

end RepulsiveChaos
