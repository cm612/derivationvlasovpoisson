module

public import RepulsiveChaos.Long.Observations
public import RepulsiveChaos.Long.End.Tent

@[expose] public section
namespace RepulsiveChaos.LongEnd
open MeasureTheory Set

theorem localCountM_rescale {n : ℕ} (a : StressPaths n) (H τ : ℝ) (i : Fin n) :
    localCountM a H τ i = localCountM a 1 (τ / H) i := by
  simp [localCountM, scaledR]

theorem prefixFull_le_local_add {n : ℕ} (p : StressParams) (a : StressPaths n)
    (full : FullStress p a) (C : ℝ)
    (hocc : ∀ t ∈ Icc 0 p.T, ∀ i : Fin n,
      localCountM full.paths 1 t (full.embed i) - localCountM a 1 t i ≤ C * logScale p.N ^ 4)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (i : Fin n) (τ : ℝ) :
    prefixFullM p a full H s τ i ≤ prefixLocalM a H s τ i +
      (if τ ∈ Icc 0 (H * s) then C * logScale p.N ^ 4 else 0) := by
  by_cases hτ : τ ∈ Icc 0 (H * s)
  · have hpos : 0 < H := lt_of_lt_of_le zero_lt_one hH.choose_spec.2.1
    have hm : τ / H ∈ Icc 0 p.T :=
      ⟨div_nonneg hτ.1 hpos.le,
        ((div_le_iff₀ hpos).2 (by simpa [mul_comm s H] using hτ.2)).trans hs.2⟩
    simp only [prefixFullM, prefixLocalM, if_pos hτ, localCountM_rescale _ H τ]
    linarith [hocc (τ / H) hm i]
  · simp [prefixFullM, prefixLocalM, hτ]

private theorem tentLocal_integrable {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s t h : ℝ) (hH : 0 < H) (hs : s ∈ Icc 0 p.T) (hh : 0 ≤ h) (i : Fin n) :
    Integrable (fun u => tent t h u * prefixLocalM a H s u i) :=
  tentK_int (fun u => prefixLocalM a H s u i) n (prefixLocalM_aesm p a ha H s hH hs i)
    (fun u => by
      rw [abs_of_nonneg (prefixLocalM_nonneg a H s u i)]
      exact prefixLocalM_le a H s u i) t h h hh le_rfl

private theorem tentFull_integrable {n : ℕ} (p : StressParams) (a : StressPaths n)
    (full : FullStress p a) (hfull : full.Valid p a) (H s t h : ℝ) (hH : 0 < H)
    (hs : s ∈ Icc 0 p.T) (hh : 0 ≤ h) (i : Fin n) :
    Integrable (fun u => tent t h u * prefixFullM p a full H s u i) := by
  classical
  let I := Icc (0 : ℝ) (H * s)
  have hmaps : MapsTo (fun u : ℝ => u / H) I (Icc 0 p.T) := by
    intro u hu
    exact ⟨div_nonneg hu.1 hH.le,
      ((div_le_iff₀ hH).2 (by simpa [mul_comm s H] using hu.2)).trans hs.2⟩
  have hx (j : Fin p.N) : ContinuousOn (fun u => full.paths.x (u / H) j) I :=
    (hfull.1 j).1.comp (continuous_id.div_const H).continuousOn hmaps
  have hcont : ContinuousOn (fun u => localCountM full.paths H u (full.embed i)) I := by
    unfold localCountM
    apply contOn_finset_sum_gen
    intro j
    have hc : ContinuousOn (fun u => scaledR full.paths H u (full.embed i) j) I :=
      ((hx (full.embed i)).sub (hx j)).norm
    have hc' : ContinuousOn (fun u => 1 + scaledR full.paths H u (full.embed i) j) I :=
      continuousOn_const.add hc
    exact hc'.rpow_const
      (fun u _ => Or.inl (ne_of_gt (by linarith [scaledR_nonneg full.paths H u (full.embed i) j])))
  have hM : AEStronglyMeasurable (fun u => prefixFullM p a full H s u i) volume := by
    have heq : (fun u => prefixFullM p a full H s u i) =
        I.indicator (fun u => localCountM full.paths H u (full.embed i)) := by
      funext u
      by_cases hu : u ∈ Icc 0 (H*s) <;> simp [prefixFullM, I, Set.indicator, hu]
    rw [heq]
    exact (aestronglyMeasurable_indicator_iff measurableSet_Icc).2
      (hcont.aestronglyMeasurable measurableSet_Icc)
  apply tentK_int (fun u => prefixFullM p a full H s u i) p.N hM _ t h h hh le_rfl
  intro u
  unfold prefixFullM
  split_ifs
  · have hb := localCountM_bounds full.paths H u (full.embed i)
    simpa only [abs_of_nonneg hb.1] using hb.2
  · simp

theorem negative_from_pointwise_occupation (C : ℝ) (hC : 0 ≤ C) :
    ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
      N₀ ≤ p.N → StressData p a → ∀ full : FullStress p a, full.Valid p a →
      (∀ t ∈ Icc 0 p.T, ∀ i : Fin n,
        localCountM full.paths 1 t (full.embed i) - localCountM a 1 t i ≤ C * logScale p.N ^ 4) →
      ∀ H s rho, speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 →
        negativeTentBudget p a full H s rho := by
  obtain ⟨N₀, hN₀⟩ := eta_occupation_small C hC
  refine ⟨N₀, ?_⟩
  intro n p a hN ha full hfull hocc H s rho hH hs _ i j e _ _ _ t _
  have hpos : 0 < H := lt_of_lt_of_le zero_lt_one hH.choose_spec.2.1
  have hell : 0 < ell p H := div_pos ha.valid.2.2.2.2.2.2.2.1 (sq_pos_of_pos hpos)
  have ht := (tent_height_facts p a ha H s hH hs i).2 t
  have hh : 0 ≤ tentHeight p a H s t i := (Real.sqrt_nonneg _).trans ht.1
  have hX : 0 ≤ C * logScale p.N ^ 4 := mul_nonneg hC (by positivity)
  have hm : ∀ u, prefixFullM p a full H s u i ≤ prefixLocalM a H s u i + C * logScale p.N ^ 4 := by
    intro u
    apply (prefixFull_le_local_add p a full C hocc hH hs i u).trans
    exact add_le_add le_rfl (by split_ifs <;> first | exact le_rfl | exact hX)
  calc
    _ ≤ tentEta p + C * logScale p.N ^ 4 * tentEta p :=
      tent_budget_add t _ _ _ _ hell hh _ _ hX hm
        (tentLocal_integrable p a ha H s t _ hpos hs hh i)
        (tentFull_integrable p a full hfull H s t _ hpos hs hh i) ht.2.1 ht.2.2.1
    _ = tentEta p * (1 + C * logScale p.N ^ 4) := by ring
    _ ≤ negativeLimit p := hN₀ p.N hN

end RepulsiveChaos.LongEnd
