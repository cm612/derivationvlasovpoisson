module

public import RieszChaos.ProofsB.S10.Corrected.Defs
public import RieszChaos.ProofsB.S5.S5Independent
public import RieszChaos.ProofsB.S5.Variation.S5InitialVariation
public import RieszChaos.ProofsB.S5.Base.S5IndependentBase

/-!
# Independent-path transport identity for the corrected operator (D1)

We prove that `mathcalTs` applied to the independent characteristic
`Φ (σ+u) σ z` is the pure velocity kick `D_z Φ · (0, Δ)`, with no additive
remainder, whenever the base time `s` lies in `[0,T]` and the offset `u`
is in `(0,1)` (so that `s+u` is an interior point of `profileTimeInterval T`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ContDiff InnerProductSpace

namespace RieszChaos.ProofsB.S10Corrected

open RieszChaos
open RieszChaos.ProofsB.S10

/-! ## Base-time derivative of the independent characteristic -/

lemma independentPath_base_hasDerivWithinAt
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s u : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (ht0 : 0 < s + u) (ht1 : s + u < T + 1)
    (z : Phase) :
    HasDerivWithinAt (fun σ => independentPath Φ σ u z)
      (vlasovField α f (s + u) (independentPath Φ s u z) -
        (fderiv ℝ (fun w : Phase => Φ (s + u) s w) z) (vlasovField α f s z))
      (profileTimeInterval T) s := by
  have hT : 0 ≤ T := le_trans hs.1 hs.2
  have hsP : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have h0P : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith⟩
  set t : ℝ := s + u with ht_def
  have htP : t ∈ profileTimeInterval T := by
    refine ⟨?_, ?_⟩
    · show 0 ≤ s + u
      exact le_of_lt ht0
    · show s + u ≤ T + 1
      exact le_of_lt ht1
  have hnhds_t : profileTimeInterval T ∈ 𝓝 t :=
    Icc_mem_nhds (by show (0 : ℝ) < s + u; exact ht0)
      (by show s + u < T + 1; exact ht1)
  let Bf : ℝ × Phase → Phase := fun p => Φ 0 p.1 p.2
  let Cf : ℝ × Phase → Phase := fun p => Φ p.1 0 p.2
  let Sprod : Set (ℝ × Phase) := profileTimeInterval T ×ˢ (Set.univ : Set Phase)
  have hBdiff : DifferentiableOn ℝ Bf Sprod :=
    hΦ.contDiffOn_backward.differentiableOn (by norm_num)
  have hBpt : (s, z) ∈ Sprod := ⟨hsP, Set.mem_univ _⟩
  set LB : ℝ × Phase →L[ℝ] Phase := fderivWithin ℝ Bf Sprod (s, z) with hLB
  have hBfd : HasFDerivWithinAt Bf LB Sprod (s, z) :=
    (hBdiff (s, z) hBpt).hasFDerivWithinAt
  have hCdiff : DifferentiableOn ℝ Cf Sprod :=
    hΦ.contDiffOn.differentiableOn (by norm_num)
  have hCpt : (t, Bf (s, z)) ∈ Sprod := ⟨htP, Set.mem_univ _⟩
  set LC : ℝ × Phase →L[ℝ] Phase := fderivWithin ℝ Cf Sprod (t, Bf (s, z)) with hLC
  have hCfd : HasFDerivWithinAt Cf LC Sprod (t, Bf (s, z)) :=
    (hCdiff (t, Bf (s, z)) hCpt).hasFDerivWithinAt
  -- Slice derivatives in the phase variable.
  have hSL : ∀ w : Phase, LB ((0 : ℝ), w) =
      (fderiv ℝ (fun y : Phase => Φ 0 s y) z) w := by
    intro w
    have hc : HasFDerivWithinAt (fun y : Phase => ((s, y) : ℝ × Phase))
        ((0 : Phase →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Phase)) Set.univ z :=
      ((hasFDerivAt_const s z).prodMk (hasFDerivAt_id z)).hasFDerivWithinAt
    have hg : HasFDerivWithinAt (fun y : Phase => Bf (s, y))
        (LB.comp ((0 : Phase →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Phase)))
        Set.univ z :=
      hBfd.comp z hc (fun y _ => ⟨hsP, Set.mem_univ _⟩)
    have h2 : fderiv ℝ (fun y : Phase => Φ 0 s y) z =
        LB.comp ((0 : Phase →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Phase)) := by
      rw [← fderivWithin_univ]
      exact hg.fderivWithin uniqueDiffWithinAt_univ
    rw [h2]
    simp
  have hCL : ∀ w : Phase, LC ((0 : ℝ), w) =
      (fderiv ℝ (fun y : Phase => Φ t 0 y) (Bf (s, z))) w := by
    intro w
    have hc : HasFDerivWithinAt (fun y : Phase => ((t, y) : ℝ × Phase))
        ((0 : Phase →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Phase)) Set.univ (Bf (s, z)) :=
      ((hasFDerivAt_const t (Bf (s, z))).prodMk (hasFDerivAt_id (Bf (s, z)))).hasFDerivWithinAt
    have hg : HasFDerivWithinAt (fun y : Phase => Cf (t, y))
        (LC.comp ((0 : Phase →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Phase)))
        Set.univ (Bf (s, z)) :=
      hCfd.comp (Bf (s, z)) hc (fun y _ => ⟨htP, Set.mem_univ _⟩)
    have h2 : fderiv ℝ (fun y : Phase => Φ t 0 y) (Bf (s, z)) =
        LC.comp ((0 : Phase →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Phase)) := by
      rw [← fderivWithin_univ]
      exact hg.fderivWithin uniqueDiffWithinAt_univ
    rw [h2]
    simp
  -- Time-slice derivative of `Cf` at `t` is the forward Vlasov field.
  have hC_time : LC ((1 : ℝ), (0 : Phase)) =
      vlasovField α f t (Φ t s z) := by
    have hcurve : HasDerivWithinAt (fun r : ℝ => ((r, Bf (s, z)) : ℝ × Phase))
        ((1 : ℝ), (0 : Phase)) (profileTimeInterval T) t :=
      (hasDerivWithinAt_id t (profileTimeInterval T)).prodMk
        (hasDerivWithinAt_const t (profileTimeInterval T) (Bf (s, z)))
    have hmap : MapsTo (fun r : ℝ => ((r, Bf (s, z)) : ℝ × Phase))
        (profileTimeInterval T) Sprod := fun r hr => ⟨hr, Set.mem_univ _⟩
    have hc := hCfd.comp_hasDerivWithinAt t hcurve hmap
    have hAt1 : HasDerivAt (fun r : ℝ => Cf (r, Bf (s, z)))
        (LC ((1 : ℝ), (0 : Phase))) t := by
      simpa [Function.comp_def, Cf] using hc.hasDerivAt hnhds_t
    have hFwd := hΦ.deriv t htP 0 h0P (Bf (s, z))
    have hAt2 : HasDerivAt (fun r : ℝ => Cf (r, Bf (s, z)))
        (vlasovField α f t (Φ t 0 (Bf (s, z)))) t := by
      simpa [Cf] using hFwd.hasDerivAt hnhds_t
    have hval := hAt1.unique hAt2
    have h0eq : Φ t 0 (Bf (s, z)) = Φ t s z := by
      simpa [Bf] using hΦ.composition t htP 0 h0P s hsP z
    rw [hval, h0eq]
  -- Derivative of `Bf (·, z)` at `s`.
  let dB : Phase := LB ((1 : ℝ), (0 : Phase))
  have hBs : HasDerivWithinAt (fun σ : ℝ => Bf (σ, z)) dB (profileTimeInterval T) s := by
    have hcurve : HasDerivWithinAt (fun r : ℝ => ((r, z) : ℝ × Phase))
        ((1 : ℝ), (0 : Phase)) (profileTimeInterval T) s :=
      (hasDerivWithinAt_id s (profileTimeInterval T)).prodMk
        (hasDerivWithinAt_const s (profileTimeInterval T) z)
    have hmap : MapsTo (fun r : ℝ => ((r, z) : ℝ × Phase))
        (profileTimeInterval T) Sprod := fun r hr => ⟨hr, Set.mem_univ _⟩
    simpa [dB, Function.comp_def, Bf] using hBfd.comp_hasDerivWithinAt s hcurve hmap
  -- The identity `r ↦ Bf (r, Φ r s z)` is constant, which determines `dB`.
  have hLB1_zero : LB ((1 : ℝ), vlasovField α f s z) = 0 := by
    have hA : HasDerivWithinAt (fun r : ℝ => Φ r s z) (vlasovField α f s z)
        (profileTimeInterval T) s := by
      have h := hΦ.deriv s hsP s hsP z
      simpa [hΦ.identity s hsP z] using h
    have hcurve1 : HasDerivWithinAt (fun r : ℝ => ((r, Φ r s z) : ℝ × Phase))
        ((1 : ℝ), vlasovField α f s z) (profileTimeInterval T) s :=
      (hasDerivWithinAt_id s (profileTimeInterval T)).prodMk hA
    have hcs1 : (fun r : ℝ => ((r, Φ r s z) : ℝ × Phase)) s = (s, z) := by
      simp [hΦ.identity s hsP z]
    have hmap1 : MapsTo (fun r : ℝ => ((r, Φ r s z) : ℝ × Phase))
        (profileTimeInterval T) Sprod := fun r hr => ⟨hr, Set.mem_univ _⟩
    have hcomp1 : HasDerivWithinAt (fun r : ℝ => Bf (r, Φ r s z))
        (LB ((1 : ℝ), vlasovField α f s z)) (profileTimeInterval T) s := by
      have hBfd' : HasFDerivWithinAt Bf LB Sprod
          ((fun r : ℝ => ((r, Φ r s z) : ℝ × Phase)) s) := by
        rw [hcs1]; exact hBfd
      simpa [Function.comp_def, Bf] using hBfd'.comp_hasDerivWithinAt s hcurve1 hmap1
    have hconst1 : HasDerivWithinAt (fun r : ℝ => Bf (r, Φ r s z)) (0 : Phase)
        (profileTimeInterval T) s := by
      refine (hasDerivWithinAt_const s (profileTimeInterval T) (Bf (s, z))).congr ?_ ?_
      · intro r hr
        exact hΦ.composition 0 h0P r hr s hsP z
      · show Bf (s, Φ s s z) = Bf (s, z)
        simp [Bf, hΦ.identity s hsP z]
    have hu : UniqueDiffWithinAt ℝ (profileTimeInterval T) s :=
      (uniqueDiffOn_Icc (by linarith : (0 : ℝ) < T + 1)) s hsP
    exact UniqueDiffWithinAt.eq_deriv (profileTimeInterval T) hu hcomp1 hconst1
  have hdB : dB = - (fderiv ℝ (fun y : Phase => Φ 0 s y) z) (vlasovField α f s z) := by
    have hsplit : ((1 : ℝ), vlasovField α f s z) =
        ((1 : ℝ), (0 : Phase)) + ((0 : ℝ), vlasovField α f s z) := by
      ext <;> simp
    have h := hLB1_zero
    rw [hsplit, map_add, hSL] at h
    exact eq_neg_of_add_eq_zero_left h
  -- Derivative of the composite `Cf (t, Bf (·, z))` at `s`.
  have hCL_eq : LC ((1 : ℝ), dB) =
      vlasovField α f t (Φ t s z) -
        (fderiv ℝ (fun y : Phase => Φ t s y) z) (vlasovField α f s z) := by
    have hfwd_cd : ContDiff ℝ 1 (fun w : Phase => Φ t 0 w) :=
      characteristic_forward_contDiff hΦ htP
    have hbwd_cd : ContDiff ℝ 1 (fun y : Phase => Φ 0 s y) :=
      characteristic_backward_contDiff hΦ hsP
    have hFwd_d : DifferentiableAt ℝ (fun w : Phase => Φ t 0 w) (Φ 0 s z) :=
      (hfwd_cd.differentiable (by simp)) (Φ 0 s z)
    have hBwd_d : DifferentiableAt ℝ (fun y : Phase => Φ 0 s y) z :=
      (hbwd_cd.differentiable (by simp)) z
    have hfderiv_comp : fderiv ℝ (fun y : Phase => Φ t s y) z =
        (fderiv ℝ (fun w : Phase => Φ t 0 w) (Φ 0 s z)).comp
          (fderiv ℝ (fun y : Phase => Φ 0 s y) z) := by
      have hfun : (fun y : Phase => Φ t s y) =
          fun y => (fun w => Φ t 0 w) ((fun y => Φ 0 s y) y) := by
        funext y
        exact (hΦ.composition t htP 0 h0P s hsP y).symm
      rw [hfun]
      exact fderiv_comp z hFwd_d hBwd_d
    have hsplit2 : ((1 : ℝ), dB) =
        ((1 : ℝ), (0 : Phase)) + ((0 : ℝ), dB) := by
      ext <;> simp
    rw [hsplit2, map_add, hCL dB, hdB, map_neg, hC_time]
    have hLv : (fderiv ℝ (fun y : Phase => Φ t s y) z) (vlasovField α f s z) =
        (fderiv ℝ (fun w : Phase => Φ t 0 w) (Φ 0 s z))
          ((fderiv ℝ (fun y : Phase => Φ 0 s y) z) (vlasovField α f s z)) := by
      rw [hfderiv_comp]
      rfl
    rw [hLv]
    abel
  -- Assemble the derivative of `independentPath Φ · u z` on the local set.
  let S' : Set ℝ := profileTimeInterval T ∩ (Set.Ioi (-u) ∩ Set.Iio (T + 1 - u))
  have hs_gt_neg : -u < s := by linarith [ht0]
  have hs_lt : s < T + 1 - u := by linarith [ht1]
  have hsS' : s ∈ S' := ⟨hsP, hs_gt_neg, hs_lt⟩
  have hS'_mem : S' ∈ 𝓝[profileTimeInterval T] s := by
    have hIoi : Set.Ioi (-u) ∈ 𝓝 s := Ioi_mem_nhds hs_gt_neg
    have hIio : Set.Iio (T + 1 - u) ∈ 𝓝 s := Iio_mem_nhds hs_lt
    exact Filter.inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Filter.inter_mem hIoi hIio))
  have hB_s' : HasDerivWithinAt (fun σ : ℝ => Bf (σ, z)) dB S' s :=
    hBs.mono (fun σ hσ => hσ.1)
  have hcurveσ : HasDerivWithinAt (fun σ : ℝ => ((σ + u, Bf (σ, z)) : ℝ × Phase))
      ((1 : ℝ), dB) S' s := by
    have h1 : HasDerivWithinAt (fun σ : ℝ => σ + u) (1 : ℝ) S' s := by
      simpa using (hasDerivWithinAt_id s S').add_const u
    exact h1.prodMk hB_s'
  have hmapσ : MapsTo (fun σ : ℝ => ((σ + u, Bf (σ, z)) : ℝ × Phase)) S' Sprod := by
    intro σ hσ
    have hσ_gt : -u < σ := hσ.2.1
    have hσ_lt : σ < T + 1 - u := hσ.2.2
    have hσu_ge : 0 ≤ σ + u := by linarith
    have hσu_le : σ + u ≤ T + 1 := by linarith
    exact ⟨⟨hσu_ge, hσu_le⟩, Set.mem_univ _⟩
  have hCfd' : HasFDerivWithinAt Cf LC Sprod
      ((fun σ : ℝ => ((σ + u, Bf (σ, z)) : ℝ × Phase)) s) := by
    have hcs : ((fun σ : ℝ => ((σ + u, Bf (σ, z)) : ℝ × Phase)) s) = (t, Bf (s, z)) := by
      simp [t]
    rw [hcs]; exact hCfd
  have hcompσ := hCfd'.comp_hasDerivWithinAt s hcurveσ hmapσ
  have hcompσ' : HasDerivWithinAt (fun σ : ℝ => Cf (σ + u, Bf (σ, z)))
      (LC ((1 : ℝ), dB)) S' s := by
    simpa [Function.comp_def, Cf] using hcompσ
  have hcongr : Set.EqOn (fun σ : ℝ => Cf (σ + u, Bf (σ, z)))
      (fun σ : ℝ => independentPath Φ σ u z) S' := by
    intro σ hσ
    have hσP : σ ∈ profileTimeInterval T := hσ.1
    have hσ_gt : -u < σ := hσ.2.1
    have hσ_lt : σ < T + 1 - u := hσ.2.2
    have hσuP : σ + u ∈ profileTimeInterval T := by
      refine ⟨?_, ?_⟩
      · linarith
      · linarith
    exact hΦ.composition (σ + u) hσuP 0 h0P σ hσP z
  have hcomp_ind : HasDerivWithinAt (fun σ : ℝ => independentPath Φ σ u z)
      (LC ((1 : ℝ), dB)) S' s :=
    hcompσ'.congr (fun σ hσ => (hcongr (x := σ) hσ).symm) (hcongr (x := s) hsS').symm
  have hfinal := hcomp_ind.mono_of_mem_nhdsWithin hS'_mem
  rw [hCL_eq] at hfinal
  simpa [t, independentPath] using hfinal

/-! ## The independent-path transport identity -/

/-- For `s ∈ [0,T]` and `0 < s+u < T+1` (so `s+u` is an interior point of
`profileTimeInterval T`), the corrected space-time transport operator applied
to the independent characteristic is exactly the velocity kick
`D_z Φ(s+u,s,z) · (0, Δ_k)` with no additive remainder. -/
theorem mathcalTs_independentPath
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {N : ℕ} {s u : ℝ} {Z : Config N} {k : Fin N}
    (hs : s ∈ Set.Icc (0 : ℝ) T) (ht0 : 0 < s + u) (ht1 : s + u < T + 1) :
    mathcalTs α T N s u Z (fun σ r Z' => independentPath Φ σ r (Z' k)) =
      (fderiv ℝ (fun z : Phase => Φ (s + u) s z) (Z k))
        (0, newtonAccel α N Z k -
          rieszField α f s (position (Z k))) := by
  have hT : 0 ≤ T := le_trans hs.1 hs.2
  have hsP : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  -- Term-by-term computation.
  unfold mathcalTs
  -- The Newton generator on a single mark.
  have hgen : phaseNewtonGenerator α N Z
      (fun Z' => independentPath Φ s u (Z' k)) =
      (fderiv ℝ (fun z : Phase => Φ (s + u) s z) (Z k))
        (velocity (Z k), newtonAccel α N Z k) := by
    have h := phaseNewtonGenerator_single α Z
      (fun z : Phase => independentPath Φ s u z) k
    simpa [independentPath] using h
  -- The offset derivative is the Vlasov field at `s+u`.
  have hderiv_u : deriv (fun r : ℝ => independentPath Φ s r (Z k)) u =
      vlasovField α f (s + u) (independentPath Φ s u (Z k)) := by
    have huniq_t : profileTimeInterval T ∈ 𝓝 (s + u) :=
      Icc_mem_nhds ht0 ht1
    have htP : s + u ∈ profileTimeInterval T := ⟨le_of_lt ht0, le_of_lt ht1⟩
    have hfwd := hΦ.deriv (s + u) htP s hsP (Z k)
    have hfwd_at : HasDerivAt (fun t' : ℝ => Φ t' s (Z k))
        (vlasovField α f (s + u) (independentPath Φ s u (Z k))) (s + u) := by
      have h := hfwd.hasDerivAt huniq_t
      simpa [independentPath] using h
    have hshift : HasDerivAt (fun r : ℝ => s + r) 1 u := by
      simpa [add_comm] using (hasDerivAt_id u).const_add s
    have hcomp := HasDerivAt.scomp u hfwd_at hshift
    simpa [independentPath, Function.comp_def] using hcomp.deriv
  -- The base-time derivative from the semigroup identity.
  have hderiv_s : derivWithin (fun σ : ℝ => independentPath Φ σ u (Z k))
      (profileTimeInterval T) s =
      vlasovField α f (s + u) (independentPath Φ s u (Z k)) -
        (fderiv ℝ (fun w : Phase => Φ (s + u) s w) (Z k))
          (vlasovField α f s (Z k)) := by
    have hd := independentPath_base_hasDerivWithinAt hΦ hs ht0 ht1 (Z k)
    have hu : UniqueDiffWithinAt ℝ (profileTimeInterval T) s :=
      (uniqueDiffOn_Icc (by linarith : (0 : ℝ) < T + 1)) s hsP
    exact hd.derivWithin hu
  rw [hgen, hderiv_s, hderiv_u]
  -- Pure algebra: `L(v,a) + (V_{s+u} - L(v,E_s)) - V_{s+u} = L(0,a-E_s)`.
  have hsplit : (velocity (Z k), newtonAccel α N Z k) -
      vlasovField α f s (Z k) =
      (0, newtonAccel α N Z k - rieszField α f s (position (Z k))) := by
    ext <;> simp [vlasovField]
  have hlin := congrArg (fun w : Phase => (fderiv ℝ (fun z : Phase => Φ (s + u) s z) (Z k)) w) hsplit
  simp only [map_sub] at hlin
  rw [← hlin]
  abel


/-! ## Sanity checks: shift invariance and the `u = 0` endpoint -/

/-- `𝒯` annihilates any function of `σ + r` alone (`𝒯(s+u) = 0`). -/
lemma mathcalTs_of_shift
    {α T : ℝ} {N : ℕ} {s u : ℝ} {Z : Config N}
    {f : ℝ → Phase}
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hf : DifferentiableAt ℝ f (s + u)) :
    mathcalTs α T N s u Z (fun σ r _ => f (σ + r)) = 0 := by
  have hT : 0 ≤ T := le_trans hs.1 hs.2
  have hsP : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have huniq : UniqueDiffWithinAt ℝ (profileTimeInterval T) s :=
    (uniqueDiffOn_Icc (by linarith : (0 : ℝ) < T + 1)) s hsP
  unfold mathcalTs
  -- Newton generator of a configuration-independent function is zero.
  have hgen : phaseNewtonGenerator α N Z (fun _ => f (s + u)) = 0 := by
    unfold phaseNewtonGenerator
    simp
  -- Base-time derivative within the interval.
  have hσ : HasDerivWithinAt (fun σ => f (σ + u)) (fderiv ℝ f (s + u) 1)
      (profileTimeInterval T) s := by
    have hshift : HasDerivWithinAt (fun σ : ℝ => σ + u) 1
        (profileTimeInterval T) s := by
      simpa using (hasDerivWithinAt_id s (profileTimeInterval T)).add_const u
    have hcomp := hf.hasFDerivAt.hasFDerivWithinAt.comp_hasDerivWithinAt s hshift
      (fun σ _ => Set.mem_univ (σ + u))
    simpa [Function.comp_def] using hcomp
  have hσeq : derivWithin (fun σ => f (σ + u)) (profileTimeInterval T) s =
      fderiv ℝ f (s + u) 1 := hσ.derivWithin huniq
  -- Offset derivative at `u`.
  have hr : HasDerivAt (fun r : ℝ => f (s + r)) (fderiv ℝ f (s + u) 1) u := by
    have hshift : HasDerivAt (fun r : ℝ => s + r) 1 u := by
      simpa [add_comm] using (hasDerivAt_id u).const_add s
    have hcomp := hf.hasFDerivAt.comp_hasDerivAt u hshift
    simpa [Function.comp_def] using hcomp
  have hreq : deriv (fun r : ℝ => f (s + r)) u = fderiv ℝ f (s + u) 1 := hr.deriv
  rw [hgen, hσeq, hreq]
  simp

/-- The independent-path transport identity at the endpoint `u = 0` for
`0 < s ≤ T`.  At `(s,u) = (0,0)` the ambient `deriv` in `u` is only
one-sided from the characteristic-family axioms, so that corner is excluded. -/
theorem mathcalTs_independentPath_zero
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {N : ℕ} {s : ℝ} {Z : Config N} {k : Fin N}
    (hs : s ∈ Set.Icc (0 : ℝ) T) (hs0 : 0 < s) :
    mathcalTs α T N s 0 Z (fun σ r Z' => independentPath Φ σ r (Z' k)) =
      (fderiv ℝ (fun z : Phase => Φ s s z) (Z k))
        (0, newtonAccel α N Z k - rieszField α f s (position (Z k))) := by
  have hT : 0 ≤ T := le_trans hs.1 hs.2
  have hsP : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hid : ∀ z : Phase, Φ s s z = z := fun z => hΦ.identity s hsP z
  unfold mathcalTs
  -- Newton generator on `id`.
  have hgen : phaseNewtonGenerator α N Z
      (fun Z' => independentPath Φ s 0 (Z' k)) =
      (velocity (Z k), newtonAccel α N Z k) := by
    have hfun : (fun Z' : Config N => independentPath Φ s 0 (Z' k)) =
        fun Z' => Z' k := by
      funext Z'
      simp [independentPath, hid]
    rw [hfun]
    have h := phaseNewtonGenerator_single α Z
      (fun z : Phase => z) k
    have hfid : fderiv ℝ (fun z : Phase => z) (Z k) =
        ContinuousLinearMap.id ℝ Phase := by
      simp
    rw [hfid] at h
    simpa using h
  have hσ : derivWithin (fun σ => independentPath Φ σ 0 (Z k))
      (profileTimeInterval T) s = 0 := by
    have huniq : UniqueDiffWithinAt ℝ (profileTimeInterval T) s :=
      (uniqueDiffOn_Icc (by linarith : (0 : ℝ) < T + 1)) s hsP
    have hσ_has : HasDerivWithinAt (fun σ => independentPath Φ σ 0 (Z k)) 0
        (profileTimeInterval T) s := by
      refine (hasDerivWithinAt_const s (profileTimeInterval T) (Z k)).congr ?_ ?_
      · intro σ hσP
        simp [independentPath, hΦ.identity σ hσP]
      · simp [independentPath, hid]
    exact hσ_has.derivWithin huniq
  have hr : deriv (fun r : ℝ => independentPath Φ s r (Z k)) 0 =
      vlasovField α f s (Z k) := by
    have hd := hasDerivAt_independentPath_zero_of_pos (α := α) (f := f)
      hΦ hs hT hs0 (Z k)
    have hz : Φ s s (Z k) = Z k := hid (Z k)
    simpa [independentPath, hz] using hd.deriv
  have hfid : fderiv ℝ (fun z : Phase => Φ s s z) (Z k) =
      ContinuousLinearMap.id ℝ Phase := by
    have hfun : (fun z : Phase => Φ s s z) = fun z : Phase => z := by
      funext z; exact hid z
    rw [hfun]
    simp
  rw [hgen, hσ, hr, hfid]
  ext <;> simp [vlasovField]


end RieszChaos.ProofsB.S10Corrected
