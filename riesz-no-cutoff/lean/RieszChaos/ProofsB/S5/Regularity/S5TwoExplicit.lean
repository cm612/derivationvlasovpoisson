module

public import RieszChaos.ProofsB.S5.Regularity.S5CharacteristicRegularity

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos

open RieszChaos.ProofsB
open RieszChaos.Proofs
open RepulsiveChaos.ExampleSplit

/-- Relation between the second iterated derivative and `fderiv (fderiv f)`. -/
lemma fderiv_fderiv_eq_curry {f : Pos → Pos} (x : Pos) :
    fderiv ℝ (fderiv ℝ f) x =
      (continuousMultilinearCurryFin1 ℝ Pos (Pos →L[ℝ] Pos))
        ((continuousMultilinearCurryRightEquiv' ℝ 1 Pos Pos)
          (iteratedFDeriv ℝ 2 f x)) := by
  have h1 : iteratedFDeriv ℝ 1 (fun y : Pos => fderiv ℝ f y) x =
      (continuousMultilinearCurryRightEquiv' ℝ 1 Pos Pos) (iteratedFDeriv ℝ 2 f x) := by
    have h := iteratedFDeriv_succ_eq_comp_right (𝕜 := ℝ) (f := f) (x := x) (n := 1)
    have h' := congrArg (fun z => (continuousMultilinearCurryRightEquiv' ℝ 1 Pos Pos) z) h.symm
    simpa using h'
  have h2 : fderiv ℝ (fderiv ℝ f) x =
      (continuousMultilinearCurryFin1 ℝ Pos (Pos →L[ℝ] Pos))
        (iteratedFDeriv ℝ 1 (fun y : Pos => fderiv ℝ f y) x) := by
    refine ContinuousLinearMap.ext fun v => ?_
    rw [continuousMultilinearCurryFin1_apply]
    have hm : (Fin.snoc (0 : Fin 0 → Pos) v : Fin 1 → Pos) = fun _ => v := by
      funext i
      fin_cases i
      simp
    rw [hm, iteratedFDeriv_one_apply]
  rw [h2, h1]

lemma continuous_uncurry_vlasovField_of_continuous {G : ℝ → Pos → Pos}
    (hG : Continuous (fun p : ℝ × Pos => G p.1 p.2)) :
    Continuous (Function.uncurry (CoulombCutoff.vlasovField G)) := by
  have hmap2 : Continuous (fun p : ℝ × Phase => (p.1, p.2.1)) := by fun_prop
  have h2 : Continuous (fun p : ℝ × Phase => G p.1 p.2.1) := by
    simpa [Function.comp_def] using hG.comp hmap2
  have h1 : Continuous (fun p : ℝ × Phase => p.2.2) := by
    simpa [Function.comp_def] using continuous_snd.comp continuous_snd
  have h := Continuous.prodMk h1 h2
  have hfun : (fun p : ℝ × Phase => (p.2.2, G p.1 p.2.1)) =
      Function.uncurry (CoulombCutoff.vlasovField G) := by
    funext p; rfl
  rw [← hfun]
  exact h

lemma continuous_fderiv_vlasovField_of_continuous {G : ℝ → Pos → Pos}
    (hGd : ∀ t : ℝ, Differentiable ℝ (G t))
    (hDG : Continuous (fun p : ℝ × Pos => fderiv ℝ (G p.1) p.2)) :
    Continuous (fun p : ℝ × Phase =>
      fderiv ℝ (CoulombCutoff.vlasovField G p.1) p.2) := by
  have hmap2 : Continuous (fun p : ℝ × Phase => (p.1, p.2.1)) := by fun_prop
  have h2 : Continuous (fun p : ℝ × Phase => fderiv ℝ (G p.1) p.2.1) := by
    simpa [Function.comp_def] using hDG.comp hmap2
  have hfun : (fun p : ℝ × Phase => fderiv ℝ (CoulombCutoff.vlasovField G p.1) p.2) =
      fun p : ℝ × Phase => CoulombCutoff.vlasovLinConst +
        CoulombCutoff.vlasovLinPart (fderiv ℝ (G p.1) p.2.1) := by
    funext p
    exact congrFun (CoulombCutoff.fderiv_vlasovField_eq (G := G) (t := p.1) (hGd p.1)) p.2
  rw [hfun]
  exact continuous_const.add (CoulombCutoff.vlasovLinPart.continuous.comp h2)

lemma continuous_vlasovLinPart_precomp {ι : Type} [TopologicalSpace ι]
    {L : ι → (Pos →L[ℝ] (Pos →L[ℝ] Pos))} (hL : Continuous L) :
    Continuous (fun i => CoulombCutoff.vlasovLinPart ∘SL
      (L i ∘SL ContinuousLinearMap.fst ℝ Pos Pos)) := by
  let X := Pos →L[ℝ] Pos
  let Z := Phase →L[ℝ] Phase
  let Rcomp : (Pos →L[ℝ] X) →L[ℝ] (Phase →L[ℝ] X) :=
    ContinuousLinearMap.precomp (𝕜₁ := ℝ) (𝕜₂ := ℝ) (𝕜₃ := ℝ) (G := X)
      (ContinuousLinearMap.fst ℝ Pos Pos)
  let Rpost : (Phase →L[ℝ] X) →L[ℝ] (Phase →L[ℝ] Z) :=
    ContinuousLinearMap.compL ℝ Phase X Z CoulombCutoff.vlasovLinPart
  have h := ((Rpost.comp Rcomp).continuous.comp hL)
  refine h.congr (fun i => ?_)
  simp [Rpost, Rcomp, ContinuousLinearMap.compL_apply, ContinuousLinearMap.precomp_apply]

lemma continuous_fderiv_fderiv_vlasovField_of_continuous {G : ℝ → Pos → Pos}
    (hGd : ∀ t : ℝ, Differentiable ℝ (G t))
    (hG2d : ∀ t : ℝ, Differentiable ℝ (fderiv ℝ (G t)))
    (hD2G : Continuous (fun p : ℝ × Pos => fderiv ℝ (fderiv ℝ (G p.1)) p.2)) :
    Continuous (fun p : ℝ × Phase =>
      fderiv ℝ (fderiv ℝ (CoulombCutoff.vlasovField G p.1)) p.2) := by
  have hmap2 : Continuous (fun p : ℝ × Phase => (p.1, p.2.1)) := by fun_prop
  have h2 : Continuous (fun p : ℝ × Phase => fderiv ℝ (fderiv ℝ (G p.1)) p.2.1) := by
    simpa [Function.comp_def] using hD2G.comp hmap2
  have h2c : Continuous (fun p : ℝ × Phase => CoulombCutoff.vlasovLinPart ∘SL
      ((fderiv ℝ (fderiv ℝ (G p.1)) p.2.1) ∘SL
        ContinuousLinearMap.fst ℝ Pos Pos)) :=
    continuous_vlasovLinPart_precomp h2
  have hfun : (fun p : ℝ × Phase =>
      fderiv ℝ (fderiv ℝ (CoulombCutoff.vlasovField G p.1)) p.2) =
      fun p : ℝ × Phase => CoulombCutoff.vlasovLinPart ∘SL
        ((fderiv ℝ (fderiv ℝ (G p.1)) p.2.1) ∘SL
          ContinuousLinearMap.fst ℝ Pos Pos) := by
    funext p
    exact (CoulombCutoff.hasFDerivAt_fderiv_vlasovField
      (G := G) (t := p.1) (z := p.2)
      (hGd p.1) (hG2d p.1 p.2.1).hasFDerivAt).fderiv
  rw [hfun]
  exact h2c

/-- Exact `C²` derivative estimate for every shifted characteristic, expressed
with explicit bounds `K₁` on `∇E_t` and `K₂` on `‖D²E_t‖` on the profile strip.
This is the `j = 2` estimate requested before the general finite-`j` theorem. -/
theorem characteristicHigherRegularity_two_explicit
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hf : StrongProfile α T f)
    (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {K₁ K₂ : ℝ} (hK₁0 : 0 ≤ K₁) (hK₂0 : 0 ≤ K₂)
    (hK₁ : ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      ‖fderiv ℝ (fun y : Pos => rieszField α f t y) x‖ ≤ K₁)
    (hK₂ : ∀ t ∈ profileTimeInterval T, ∀ x : Pos,
      ‖iteratedFDeriv ℝ 2 (fun y : Pos => rieszField α f t y) x‖ ≤ K₂) :
    ∀ t ∈ profileTimeInterval T, ∀ s ∈ profileTimeInterval T, ∀ z : Phase,
      ContDiff ℝ 2 (fun w : Phase => Φ t s w) ∧
      ‖fderiv ℝ (fun w : Phase => Φ t s w) z‖ ≤
        Real.exp ((1 + K₁) * |t - s|) ∧
      ‖iteratedFDeriv ℝ 2 (fun w : Phase => Φ t s w) z‖ ≤
        K₂ * |t - s| * Real.exp (3 * (1 + K₁) * |t - s|) := by
  have hT : 0 < T := hf.hT
  have hC2 : C2Profile α T f := hf.toBaseProfile.toC2
  obtain ⟨φ, hφchar, hφflow⟩ := pr_vlasov_characteristics hα hC2
  have hclamp := characteristic_eq_clampedFlow hf.toBaseProfile hΦ hφchar hφflow
  let G : ℝ → Pos → Pos := fun t x => rieszField α f (flowClamp T t) x
  have hprG : pr_G α T f = G := rfl
  have hφflowG : CoulombCutoff.IsTimeDepFlow (CoulombCutoff.vlasovField G) φ := by
    rw [← hprG]
    exact hφflow
  have hGdiff : ∀ t : ℝ, Differentiable ℝ (G t) := fun t => by
    have hcd := contDiff_rieszField hα hf (flowClamp_mem hT t) 2
    exact hcd.differentiable (by norm_num)
  have hG2diff : ∀ t : ℝ, Differentiable ℝ (fderiv ℝ (G t)) := fun t => by
    have hcd : ContDiff ℝ 2 (G t) := contDiff_rieszField hα hf (flowClamp_mem hT t) 2
    have hcd1 : ContDiff ℝ 1 (fderiv ℝ (G t)) := hcd.fderiv_right (m := 1) (by norm_num)
    exact hcd1.differentiable (by norm_num)
  have hGcont : Continuous (fun p : ℝ × Pos => G p.1 p.2) := by
    have hbase := rieszField_continuousOn (f := f) hα hC2
    have hmap : Continuous (fun p : ℝ × Pos => (flowClamp T p.1, p.2)) :=
      ((continuous_flowClamp T).comp continuous_fst).prodMk continuous_snd
    have hmapOn : ContinuousOn (fun p : ℝ × Pos => (flowClamp T p.1, p.2))
        (Set.univ : Set (ℝ × Pos)) := hmap.continuousOn
    have hcomp := hbase.comp hmapOn
      (fun p _ => ⟨flowClamp_mem hT p.1, mem_univ _⟩)
    exact continuousOn_univ.mp (by simpa [G, Function.comp_def] using hcomp)
  have hGderiv_cont : Continuous (fun p : ℝ × Pos =>
      fderiv ℝ (G p.1) p.2) := by
    have hbase := rieszFieldDeriv_continuousOn (f := f) hα hC2
    have hmap : Continuous (fun p : ℝ × Pos => (flowClamp T p.1, p.2)) :=
      ((continuous_flowClamp T).comp continuous_fst).prodMk continuous_snd
    have hmapOn : ContinuousOn (fun p : ℝ × Pos => (flowClamp T p.1, p.2))
        (Set.univ : Set (ℝ × Pos)) := hmap.continuousOn
    have hcomp := hbase.comp hmapOn
      (fun p _ => ⟨flowClamp_mem hT p.1, mem_univ _⟩)
    have hfun : (fun p : ℝ × Pos => fderiv ℝ (G p.1) p.2) =
        fun p : ℝ × Pos => rieszFieldDeriv α f (flowClamp T p.1) p.2 := by
      funext p
      exact (rieszField_hasFDerivAt hα hC2 (flowClamp_mem hT p.1) p.2).fderiv
    rw [hfun]
    exact continuousOn_univ.mp (by simpa [Function.comp_def] using hcomp)
  have hGcontD2 : ContinuousOn (fun p : ℝ × Pos =>
      iteratedFDeriv ℝ 2 (fun y : Pos => rieszField α f p.1 y) p.2)
      (profileTimeInterval T ×ˢ Set.univ) :=
    joint_continuous_iteratedFDeriv_rieszField hα hf 2 (by norm_num)
  have hFFGcont : Continuous (fun p : ℝ × Pos =>
      fderiv ℝ (fderiv ℝ (G p.1)) p.2) := by
    have hmap : Continuous (fun p : ℝ × Pos => (flowClamp T p.1, p.2)) :=
      ((continuous_flowClamp T).comp continuous_fst).prodMk continuous_snd
    have hcomp : ContinuousOn (fun p : ℝ × Pos =>
        iteratedFDeriv ℝ 2 (fun y : Pos => rieszField α f (flowClamp T p.1) y) p.2)
        (Set.univ : Set (ℝ × Pos)) := by
      have hmapOn : ContinuousOn (fun p : ℝ × Pos => (flowClamp T p.1, p.2))
          (Set.univ : Set (ℝ × Pos)) := hmap.continuousOn
      have hraw := hGcontD2.comp hmapOn
        (fun p _ => ⟨flowClamp_mem hT p.1, mem_univ _⟩)
      refine hraw.congr (fun p _ => ?_)
      rfl
    let e2 : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Pos) Pos →L[ℝ]
        (Pos →L[ℝ] (Pos →L[ℝ] Pos)) :=
      (continuousMultilinearCurryFin1 ℝ Pos (Pos →L[ℝ] Pos)).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (continuousMultilinearCurryRightEquiv' ℝ 1 Pos Pos).toContinuousLinearEquiv.toContinuousLinearMap
    have hfun : (fun p : ℝ × Pos => fderiv ℝ (fderiv ℝ (G p.1)) p.2) =
        fun p : ℝ × Pos => e2 (iteratedFDeriv ℝ 2 (fun y : Pos => G p.1 y) p.2) := by
      funext p
      exact fderiv_fderiv_eq_curry p.2
    rw [hfun]
    exact e2.continuous.comp (continuousOn_univ.mp hcomp)
  let F : ℝ → Phase → Phase := CoulombCutoff.vlasovField G
  have hFG : ∀ t z, F t z = (z.2, G t z.1) := fun t z => rfl
  have hFc : Continuous (Function.uncurry F) :=
    continuous_uncurry_vlasovField_of_continuous hGcont
  have hDF : Continuous (fun p : ℝ × Phase => fderiv ℝ (F p.1) p.2) :=
    continuous_fderiv_vlasovField_of_continuous hGdiff hGderiv_cont
  have hF2 : ∀ t : ℝ, ContDiff ℝ 2 (F t) := by
    intro t
    have hcdG : ContDiff ℝ 2 (G t) := contDiff_rieszField hα hf (flowClamp_mem hT t) 2
    have hfun : F t = fun z : Phase => (z.2, G t z.1) := by
      funext z; exact hFG t z
    rw [hfun]
    exact contDiff_snd.prodMk (hcdG.comp contDiff_fst)
  have hD2F : Continuous (fun p : ℝ × Phase => fderiv ℝ (fderiv ℝ (F p.1)) p.2) :=
    continuous_fderiv_fderiv_vlasovField_of_continuous hGdiff hG2diff hFFGcont
  have hKG : ∀ t : ℝ, ∀ x : Pos,
      ‖fderiv ℝ (G t) x‖ ≤ K₁ := by
    intro t x
    have h := hK₁ (flowClamp T t) (flowClamp_mem hT t) x
    have hGfd : fderiv ℝ (G t) x =
        fderiv ℝ (fun y : Pos => rieszField α f (flowClamp T t) y) x := rfl
    rwa [hGfd]
  have hK2G : ∀ t : ℝ, ∀ x : Pos,
      ‖fderiv ℝ (fderiv ℝ (G t)) x‖ ≤ K₂ := by
    intro t x
    have hnorm : ‖fderiv ℝ (fderiv ℝ (G t)) x‖ =
        ‖iteratedFDeriv ℝ 2 (fun y : Pos => rieszField α f (flowClamp T t) y) x‖ := by
      have h1 : ‖fderiv ℝ (fderiv ℝ (G t)) x‖ =
          ‖iteratedFDeriv ℝ 1 (fun y : Pos => fderiv ℝ (G t) y) x‖ := by
        rw [norm_iteratedFDeriv_one]
      rw [h1, norm_iteratedFDeriv_fderiv (n := 1)]
    rw [hnorm]
    exact hK₂ (flowClamp T t) (flowClamp_mem hT t) x
  have hKF : ∀ t : ℝ, ∀ z : Phase, ‖fderiv ℝ (F t) z‖ ≤ 1 + K₁ := by
    intro t z
    have h := CoulombCutoff.norm_fderiv_vlasovField_le (G := G) (t := t) (hGdiff t) z
    have h1 : ‖fderiv ℝ (G t) z.1‖ ≤ K₁ := hKG t z.1
    have h3 : ‖fderiv ℝ (F t) z‖ ≤ 1 + ‖fderiv ℝ (G t) z.1‖ := by
      simp [F] at h ⊢
      exact h
    exact h3.trans (by linarith)
  have hK2F : ∀ t : ℝ, ∀ z : Phase,
      ‖fderiv ℝ (fderiv ℝ (F t)) z‖ ≤ K₂ := by
    intro t z
    have hfd := CoulombCutoff.hasFDerivAt_fderiv_vlasovField
      (G := G) (t := t) (z := z)
      (hGdiff t) (hG2diff t z.1).hasFDerivAt
    rw [hfd.fderiv]
    have h1 : ‖CoulombCutoff.vlasovLinPart.comp
        ((fderiv ℝ (fderiv ℝ (G t)) z.1).comp (ContinuousLinearMap.fst ℝ Pos Pos))‖ ≤
        ‖fderiv ℝ (fderiv ℝ (G t)) z.1‖ := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have hcomp : ‖(fderiv ℝ (fderiv ℝ (G t)) z.1).comp
          (ContinuousLinearMap.fst ℝ Pos Pos)‖ ≤ ‖fderiv ℝ (fderiv ℝ (G t)) z.1‖ := by
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        simp
      calc ‖CoulombCutoff.vlasovLinPart‖ *
            ‖(fderiv ℝ (fderiv ℝ (G t)) z.1).comp (ContinuousLinearMap.fst ℝ Pos Pos)‖
          ≤ 1 * ‖fderiv ℝ (fderiv ℝ (G t)) z.1‖ :=
            mul_le_mul CoulombCutoff.norm_vlasovLinPart_le hcomp
              (norm_nonneg ((fderiv ℝ (fderiv ℝ (G t)) z.1).comp
                (ContinuousLinearMap.fst ℝ Pos Pos))) zero_le_one
        _ = ‖fderiv ℝ (fderiv ℝ (G t)) z.1‖ := one_mul _
    exact h1.trans (hK2G t z.1)
  let KF : NNReal := ⟨1 + K₁, by linarith⟩
  let K2F : NNReal := ⟨K₂, hK₂0⟩
  have hKF' : ∀ t z, ‖fderiv ℝ (F t) z‖ ≤ (KF : ℝ) := fun t z => hKF t z
  have hK2F' : ∀ t z, ‖fderiv ℝ (fderiv ℝ (F t)) z‖ ≤ (K2F : ℝ) := fun t z => hK2F t z
  intro t ht s hs z
  have hfd2 := CoulombCutoff.flow_contDiff_two (K := KF) (K₂ := K2F)
    hFc hF2 hDF hD2F hKF' hK2F' hφflowG t s
  obtain ⟨hcdφ, hboundφ⟩ := hfd2
  have heq : (fun w : Phase => Φ t s w) = fun w : Phase => φ t s w :=
    funext (hclamp t ht s hs)
  have hcdΦ : ContDiff ℝ 2 (fun w : Phase => Φ t s w) := by
    rw [heq]; exact hcdφ
  have hKFval : (KF : ℝ) = 1 + K₁ := rfl
  have hK2val : (K2F : ℝ) = K₂ := rfl
  have hb1 : ‖fderiv ℝ (fun w : Phase => φ t s w) z‖ ≤
      Real.exp ((1 + K₁) * |t - s|) := by
    have h := (hboundφ z).1
    rw [hKFval] at h
    exact h
  have hb2 : ‖iteratedFDeriv ℝ 2 (fun w : Phase => φ t s w) z‖ ≤
      K₂ * |t - s| * Real.exp (3 * (1 + K₁) * |t - s|) := by
    have h := (hboundφ z).2
    rw [hKFval, hK2val] at h
    exact h
  refine ⟨hcdΦ, ?_, ?_⟩
  · rw [heq]
    exact hb1
  · rw [heq]
    exact hb2

end RieszChaos
