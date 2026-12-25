module

public import ChaosF.Section7.Proofs.StgFixGrid
public import ChaosF.Section7.Proofs.ArrProbeSets
public import ChaosF.Section7.Proofs.ArrProbeLift
public import ChaosF.Section7.Proofs.ArrProbeDensity
public import ChaosF.Section7.Proofs.ArrProbeScales
public import ChaosF.Section7.Proofs.ArrProbeWindow
public import ChaosF.Section7.Proofs.ArrProbeCount
public import ChaosF.Section7.Proofs.ArrProbeIndependent
public import ChaosF.Section7.Proofs.ArrProbeTuple
public import ChaosF.Section7.Proofs.ArrProbeGlue
public import ChaosF.Section7.RestartDefs
public import ChaosF.Section6.Proofs.PairCapFast
public import ChaosF.Section6.Proofs.NotCandidate
public import ChaosF.Section6.Proofs.CoarseKernels

/-! # Fine disjoint tuples with fine visits in a short window -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory S6 S7
open scoped ENNReal

/-- The fixed-time coarse event: a fast tuple at time `b` with distance at most `20 R + 4 σ u`. -/
def stg_fix_coarse (N : ℕ) {n : ℕ} (F : Pred) (s b σ u : ℝ)
    (Q' : (Fin (n + 2) → Phase) → Prop) : Set (Fin (n + 2) → Phase) :=
  {w | Q' w ∧ scBf N / 4 ≤ ‖(F.E.φ F.α s (w 0) - F.E.φ F.α s (w 1)).2‖ ∧
    ‖(F.E.φ F.α s (w 0) - F.E.φ F.α s (w 1)).2‖ ≤ 3 * u ∧
    ‖(F.E.φ b s (w 0) - F.E.φ b s (w 1)).1‖ ≤ 20 * scRf N + 4 * σ * u}

/-- Lipschitz bound for the positions of a pair, from a bound on its velocities. -/
theorem stg_fix_pos_lip {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (i j : Fin N) (V : ℝ)
    (hV : ∀ v ∈ Icc s F.θ, ‖(F.rel s Z i j v).2‖ ≤ V) :
    ∀ v ∈ Icc s F.θ, ∀ v' ∈ Icc s F.θ, ‖(F.rel s Z i j v).1 - (F.rel s Z i j v').1‖ ≤ V * |v - v'| := by
  have hp := h.env.data.pad_pos
  have hwin (u : ℝ) (hu : u ∈ Icc F.α F.θ) : u ∈ paddedWindow F.E.T pad :=
    ⟨by linarith [h.ok.start, hu.1], by linarith [h.ok.stop, hu.2]⟩
  have hder (v : ℝ) (hv : v ∈ Icc F.α F.θ) :
      HasDerivAt (fun u => (F.rel s Z i j u).1) (F.rel s Z i j v).2 v := by
    have hd := ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt v
      (h.env.flow.deriv s (hwin s h.mem) v (hwin v hv) (Z i))).sub
      ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt v
      (h.env.flow.deriv s (hwin s h.mem) v (hwin v hv) (Z j)))
    exact hd
  intro v hv v' hv'
  have hder' : ∀ u ∈ Icc s F.θ,
      HasDerivWithinAt (fun u => (F.rel s Z i j u).1) (F.rel s Z i j u).2 (Icc s F.θ) u :=
    fun u hu => (hder u ⟨h.mem.1.trans hu.1, hu.2⟩).hasDerivWithinAt
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder' hV (convex_Icc _ _) hv' hv

/-- The fixed-time coarse event is measurable. -/
theorem stg_fix_coarse_meas {F : Pred} {N n : ℕ} (s : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hpad : scTau N ≤ pad / 2)
    (b σ u : ℝ) (hbI : b ∈ Icc F.α F.θ) (Q' : (Fin (n + 2) → Phase) → Prop)
    (hQ : MeasurableSet {w | Q' w}) : MeasurableSet (stg_fix_coarse N F s b σ u Q') := by
  obtain ⟨k, _, _, hke, hc⟩ := coarse_kernel_path_meas s P Bs T pad Cf cf h hpad
  let W := Fin (n + 2) → Phase
  have hhor (t : ℝ) (ht : t ∈ Icc F.α F.θ) : t ∈ F.hor N :=
    ⟨ht.1, by linarith [ht.2, h.ok.length]⟩
  have hvel (i : Fin (n + 2)) (t : ℝ) (ht : t ∈ Icc F.α F.θ) :
      Continuous (fun w : W => F.E.φ t s (w i)) := by
    have hp : Continuous (fun w : W => (w i, t)) := (continuous_apply i).prodMk continuous_const
    simpa only [Function.comp_def, hke _ (hhor t ht)] using hc.comp hp
  have hαI : F.α ∈ Icc F.α F.θ := ⟨le_rfl, h.ok.order⟩
  have hspeed : MeasurableSet {w : W | scBf N / 4 ≤ ‖(F.E.φ F.α s (w 0) - F.E.φ F.α s (w 1)).2‖} :=
    measurableSet_le measurable_const
      ((((hvel 0 F.α hαI).sub (hvel 1 F.α hαI)).snd).norm.measurable)
  have hvelo : MeasurableSet {w : W | ‖(F.E.φ F.α s (w 0) - F.E.φ F.α s (w 1)).2‖ ≤ 3 * u} :=
    measurableSet_le
      ((((hvel 0 F.α hαI).sub (hvel 1 F.α hαI)).snd).norm.measurable) measurable_const
  have hpos : MeasurableSet {w : W | ‖(F.E.φ b s (w 0) - F.E.φ b s (w 1)).1‖ ≤
      20 * scRf N + 4 * σ * u} :=
    measurableSet_le ((((hvel 0 b hbI).sub (hvel 1 b hbI)).fst).norm.measurable) measurable_const
  unfold stg_fix_coarse
  exact hQ.inter (hspeed.inter (hvelo.inter hpos))

/-- Shift lemma for the short window: a fine visit of `Y` in `[b, b + σ]` moves to the
fixed-time coarse event after an independent shift of the selected offsets. -/
theorem stg_fix_shift {F : Pred} {N n : ℕ} (s : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hexp : Real.exp (max 1 Cf * scTau N) ≤ 2)
    (hd : 2 * Cf * scTau N ≤ scBf N / 8)
    (hs : 2 * Cf * scTau N + 2 * (scRf N / scTau N) ≤ scBf N / 2)
    (hr : 16 * scRf N ≤ scBf N)
    {b σ u z κ : ℝ} (hb : s ≤ b) (hσ : 0 ≤ σ) (hT : b + σ ≤ F.θ) (hu : scBf N / 4 ≤ u)
    (hzρ : z ≤ scRho N) (hκ : 0 < κ) (hκρ : κ * scRho N ≤ scRf N)
    (Y : Config N) (S : Finset (Fin N)) (ξ : Fin N → Pos) (hξ : ∀ i ∈ S, ‖ξ i‖ ≤ 1)
    (m : Fin (n + 2) → Fin N) (hf : Y ∈ arr_probe_fine F s b (b + σ) κ z (m 0) (m 1))
    (hv2 : ‖(F.rel s Y (m 0) (m 1) F.α).2‖ ≤ 2 * u)
    (Q' : (Fin (n + 2) → Phase) → Prop)
    (hq : Q' fun r => (Y + arrShift S (scRf N) ξ) (m r)) :
    (fun r => (Y + arrShift S (scRf N) ξ) (m r)) ∈ stg_fix_coarse N F s b σ u Q' := by
  have hR : 0 ≤ scRf N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hB : 0 ≤ scBf N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  let Z := Y + arrShift S (scRf N) ξ
  let x := fun i => if i ∈ S then ξ i else 0
  have hx : ∀ i, ‖x i‖ ≤ 1 := by
    intro i
    by_cases hi : i ∈ S
    · simpa [x, hi] using hξ i hi
    · simp [x, hi]
  have hu' : shift Z x = Y := arr_probe_shift_undo S Y ξ
  obtain ⟨hv, t, ht, hdz⟩ := hf
  have ht' : t ∈ Icc s F.θ := Icc_subset_Icc hb hT ht
  have hv' := (arr_probe_motion s Z P Bs T pad Cf cf h hexp hs hr x hx (m 0) (m 1)
    (by rw [hu']; exact hv)).1
  have hco := probe_time_support s Z P Bs T pad Cf cf κ z h hexp hκ.le hzρ hκρ x hx
    (m 0) (m 1) (show t ∈ _ from ⟨ht', by rw [hu']; exact hdz⟩)
  have hsh0 := nc_shift_bound s P Bs T pad Cf cf h hexp Z x hx (m 0) (m 1) F.α
    ⟨le_rfl, h.mem.1.trans h.mem.2⟩
  rw [hu'] at hsh0
  have hsh : ‖(F.rel s Y (m 0) (m 1) F.α).2 - (F.rel s Z (m 0) (m 1) F.α).2‖ ≤ 4 * scRf N := by
    have h1 := norm_snd_le (F.rel s Y (m 0) (m 1) F.α - F.rel s Z (m 0) (m 1) F.α)
    rw [Prod.snd_sub] at h1
    exact h1.trans hsh0
  have hspZ : ‖(F.rel s Z (m 0) (m 1) F.α).2‖ ≤ 3 * u := by
    have h1 := norm_sub_norm_le (F.rel s Z (m 0) (m 1) F.α).2 (F.rel s Y (m 0) (m 1) F.α).2
    rw [norm_sub_rev] at h1
    linarith
  have hVel : ∀ v ∈ Icc s F.θ, ‖(F.rel s Z (m 0) (m 1) v).2‖ ≤ 4 * u := by
    intro v hvI
    have h1 := (norm_sub_norm_le _ _).trans
      (cap_rel_vel_bound s Z P Bs T pad Cf cf h (m 0) (m 1) v ⟨h.mem.1.trans hvI.1, hvI.2⟩)
    linarith
  have hLip := stg_fix_pos_lip s Z P Bs T pad Cf cf h (m 0) (m 1) (4 * u) hVel
  have hpos : ‖(F.rel s Z (m 0) (m 1) b).1‖ ≤ 20 * scRf N + 4 * σ * u := by
    have hbI : b ∈ Icc s F.θ := ⟨hb, by linarith [hT, hσ]⟩
    have h1 := hLip b hbI t ht'
    have h2 : |b - t| ≤ σ := abs_le.mpr ⟨by linarith [ht.2, hσ], by linarith [ht.1, hσ]⟩
    have h3 : 4 * u * |b - t| ≤ 4 * u * σ := mul_le_mul_of_nonneg_left h2 (by linarith)
    have h4 : ‖(F.rel s Z (m 0) (m 1) t).1‖ ≤ 20 * scRf N := by
      have := hco.2
      linarith
    have h5 : ‖(F.rel s Z (m 0) (m 1) b).1‖ ≤
        ‖(F.rel s Z (m 0) (m 1) b).1 - (F.rel s Z (m 0) (m 1) t).1‖ +
          ‖(F.rel s Z (m 0) (m 1) t).1‖ := by
      calc _ = ‖((F.rel s Z (m 0) (m 1) b).1 - (F.rel s Z (m 0) (m 1) t).1) +
            (F.rel s Z (m 0) (m 1) t).1‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    linarith
  rw [stg_fix_coarse, Set.mem_ofPred_eq]
  exact ⟨hq, hv', hspZ, hpos⟩

/-- Fine disjoint tuples with fine visits in the short window `[b, b + σ]`. -/
theorem stg_probe_fixed (P : Prof) (_hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ : ℝ)
    (hκ : 0 < κ) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (back : Bool), N₀ ≤ N →
      F.Setup (L.I.from' back) P Bs T pad Cf cf N → L.I.a ∈ Icc F.α F.θ → L.I.a ≤ L.I.b →
      L.I.b ≤ L.T' → L.T' ≤ F.θ →
      ∀ σ u : ℝ, 0 ≤ σ → L.I.b + σ ≤ L.T' → scBf N / 4 ≤ u →
      ∀ Q Q' : (Fin (n + 2) → Phase) → Prop, MeasurableSet {w | Q' w} →
      (∀ w (ξ : Pos), ‖ξ‖ ≤ 3 → Q w → Q' (Function.update w 1 ((w 1).1 + scRf N • ξ, (w 1).2))) →
      ∀ m : ℝ, 0 ≤ m →
      (N : ℝ≥0∞) ^ (n + 2) * (Measure.pi fun _ : Fin (n + 2) => RepulsiveChaos.markLaw F.E.f (L.I.from' back))
          (stg_fix_coarse N F (L.I.from' back) L.I.b σ u Q') ≤ ENNReal.ofReal m →
      ∀ z ∈ Icc (F.E.ε N) (scRho N), ∀ k : ℕ,
      productLaw F.E.f (L.I.from' back) N {Z | ∃ M : Fin k → Fin (n + 2) → Fin N,
        Function.Injective (Function.uncurry M) ∧ ∀ e,
          Fine F L back Z (ypos F L back Z) κ z (Icc L.I.b (L.I.b + σ)) (M e 0) (M e 1) ∧
          spd F L back Z (M e 0) (M e 1) ≤ 2 * u ∧ Q fun r => Z (M e r)} ≤
        ENNReal.ofReal ((C * (1 + σ * u / z) * (z / scRf N) ^ 3 * m) ^ k / k.factorial) := by
  obtain ⟨C₁, hC₁, hlift⟩ := arr_probe_lift
  obtain ⟨K, hK, hdens⟩ := arr_probe_density P Bs T pad Cf cf
  obtain ⟨N₁, h₁⟩ := arr_probe_scales Cf κ hκ Bs
  obtain ⟨N₂, h₂⟩ := arr_probe_window P Bs T pad Cf cf
  refine ⟨K * C₁ * (3 * (4 * (4 + κ)) ^ 3), by positivity, N₁ + N₂ + 2, ?_⟩
  intro F N L back hN h ha hab _ hT σ u hσ hbσ hu Q Q' hQ hQQ' m hm hmean z hz k
  let s := L.I.from' back
  let b := L.I.b
  have hb : s ≤ b := by
    cases back
    · exact hab
    · exact le_rfl
  obtain ⟨hexp, hsmall, hκρ, hd, hs, hr⟩ := h₁ N (by omega) (by omega)
  obtain ⟨hpad, hρ, hε⟩ := h₂ F N s (by omega) h
  obtain ⟨hg, hcomp, hμ, hprob⟩ := hdens F N s h
  let ν := RepulsiveChaos.markLaw F.E.f s
  let _ : IsProbabilityMeasure ν := hprob
  let μ := Measure.pi (fun _ : Fin N => ν)
  have hB0 : 0 ≤ scBf N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hR0 : 0 ≤ scRf N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hu0 : 0 ≤ u := by linarith
  have hbI : b ∈ Icc F.α F.θ := ⟨ha.1.trans hab, by linarith [hbσ, hσ, hT]⟩
  have hbσθ : b + σ ≤ F.θ := hbσ.trans hT
  have hz0 : 0 < z := hε.trans_le hz.1
  have hzρ : z ≤ scRho N := hz.2
  have hzR : z ≤ scRf N := hz.2.trans hρ
  let E := stg_fix_coarse N F s b σ u Q'
  have hE : MeasurableSet E := stg_fix_coarse_meas s P Bs T pad Cf cf h hpad b σ u hbI Q' hQ
  let W := fun p : Fin (n + 2) → Fin N => {Y : Config N |
    Fine F L back Y (ypos F L back Y) κ z (Icc b (b + σ)) (p 0) (p 1) ∧
      spd F L back Y (p 0) (p 1) ≤ 2 * u ∧ Q fun r => Y (p r)}
  have hu1 : 0 ≤ 1 + σ * u / z := by
    have := div_nonneg (mul_nonneg hσ hu0) hz0.le
    linarith
  have ha0 : 0 ≤ K * C₁ * (3 * (4 * (4 + κ)) ^ 3) * (1 + σ * u / z) * (z / scRf N) ^ 3 := by
    have h1 : 0 ≤ K * C₁ * (3 * (4 * (4 + κ)) ^ 3) := by positivity
    exact mul_nonneg (mul_nonneg h1 hu1) (pow_nonneg (div_nonneg hz0.le hR0) 3)
  refine arr_probe_count_of_mean (k := k) μ W ((Measure.pi fun _ : Fin (n + 2) => ν) E)
    (K * C₁ * (3 * (4 * (4 + κ)) ^ 3) * (1 + σ * u / z) * (z / scRf N) ^ 3) m ha0 hm hmean ?_
  intro M hM
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = 3 * (1 + σ * u / z) * ((4 * (4 + κ)) ^ 3 * (z / scRf N) ^ 3) :=
    ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by
    rw [hDdef]
    exact mul_nonneg (mul_nonneg (by norm_num) hu1)
      (mul_nonneg (by positivity) (pow_nonneg (div_nonneg hz0.le hR0) 3))
  have hKD : K * C₁ * (3 * (4 * (4 + κ)) ^ 3) * (1 + σ * u / z) * (z / scRf N) ^ 3 = K * C₁ * D := by
    rw [hDdef]
    ring
  let j : Fin k ↪ Fin N := ⟨fun e => M e 1, by
    intro e₁ e₂ huv
    have huv' : (e₁, (1 : Fin (n + 2))) = (e₂, 1) := hM huv
    exact congrArg Prod.fst huv'⟩
  let A := {Y : Config N | ∀ e, Y ∈ arr_probe_fine F s b (b + σ) κ z (M e 1) (M e 0)}
  let B := {Y : Config N | ∀ e, (fun r => Y (M e r)) ∈ E}
  have hA : MeasurableSet A := by
    unfold A
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun e =>
      arr_probe_fine_meas s P Bs T pad Cf cf h b (b + σ) (κ * z) hb hbσθ (M e 1) (M e 0)
  have hB : MeasurableSet B := by
    unfold B
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun e =>
      hE.preimage (measurable_pi_iff.mpr fun r => measurable_pi_apply (M e r))
  have hWA : (⋂ e, W (M e)) ⊆ A := by
    intro Y hY e
    exact arr_probe_reverse F s b (b + σ) κ z (M e 0) (M e 1) (mem_iInter.mp hY e).1.2
  have hWB : ∀ Y ∈ ⋂ e, W (M e), ∀ ξ : Fin N → Pos,
      (∀ i ∈ Finset.univ.image j, ‖ξ i‖ ≤ 1) →
      Y + arrShift (Finset.univ.image j) (scRf N) ξ ∈ B := by
    intro Y hY ξ hξ e
    have he := mem_iInter.mp hY e
    refine stg_fix_shift s P Bs T pad Cf cf h hexp hd hs hr hb hσ hbσθ hu hzρ hκ hκρ Y _ ξ hξ
      (M e) he.1.2 he.2.1 Q' ?_
    rw [arr_probe_tuple M hM j (fun _ => rfl)]
    exact hQQ' _ _ ((hξ _ (Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩)).trans
      (by norm_num)) he.2.2
  have hν : μ B = ((Measure.pi fun _ : Fin (n + 2) => ν) E) ^ k :=
    arr_coarse_family ν E hE M hM
  have hgrid : ∀ Y ∈ B, volume {x : Fin k → Pos | (∀ e, ‖x e‖ ≤ 1) ∧
      Y - arrShift (Finset.univ.image j) (scRf N) (Function.extend j x 0) ∈ A} ≤
      ENNReal.ofReal (D ^ k) := by
    intro Y hY
    rw [hDdef]
    refine stg_fix_fine_grid s Y _ (arr_probe_matching M hM) j (fun _ => rfl) P Bs T pad Cf cf h
      hexp hsmall hb hσ hbσθ hz0 hzρ hzR hκ hκρ hd hs hr ?_ ?_
    · intro e
      change scBf N / 4 ≤ ‖(F.rel s Y (M e 1) (M e 0) F.α).2‖
      rw [Pred.rel, Prod.snd_sub, norm_sub_rev]
      exact (hY e).2.1
    · intro e
      change ‖(F.rel s Y (M e 1) (M e 0) F.α).2‖ ≤ 3 * u
      rw [Pred.rel, Prod.snd_sub, norm_sub_rev]
      exact (hY e).2.2.1
  have hX0 : 0 ≤ K * C₁ * D := mul_nonneg (mul_nonneg hK.le hC₁.le) hD0
  rw [hKD, mul_pow, ← hν, ← ENNReal.ofReal_pow hX0]
  exact hlift j (scRf N) _ hg K hK hcomp μ hμ _ A B hA hB hWA hWB D hD0 hgrid

end ChaosF.Proofs
