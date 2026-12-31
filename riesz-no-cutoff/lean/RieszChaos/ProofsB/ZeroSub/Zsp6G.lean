module

public import RieszChaos.ProofsB.ZeroSub.Zsp6F

/-! # zsp_6, part G: the value of the chain-rule derivative and the proof of `zsp_6_residual`. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ} {χ : ℝ → ℝ}

/-- The five summands of the pair sum (for the value of the chain rule). -/
noncomputable def zsp6Q1 {N : ℕ} (K : Phase → Phase → ℝ) (Z : Config N) (i j : Fin N) : ℝ :=
  K (Z i) (Z j) + K (Z j) (Z i)

noncomputable def zsp6Q3 {N : ℕ} (α : ℝ) (g : ℝ → Phase → ℝ) (s : ℝ) (P : Phase → Phase → ℝ)
    (Z : Config N) (i j : Fin N) : ℝ :=
  (∫ v, linearisedKernel α g s v (Z i) * P v (Z j) ∂(vlasovMeasure g s))
    + ∫ v, P (Z i) v * linearisedKernel α g s v (Z j) ∂(vlasovMeasure g s)

noncomputable def zsp6Q5 {N : ℕ} (P : Phase → Phase → ℝ) (Z : Config N) (e ef : Pos → Pos)
    (i j : Fin N) : ℝ :=
  inner ℝ (beG P (Z i) (Z j)) (e (position (Z i)) - ef (position (Z i)))
    + inner ℝ (beG P (Z j) (Z i)) (e (position (Z j)) - ef (position (Z j)))

/-- The value of the chain-rule derivative of `zsp6_pair_deriv` equals the target. -/
theorem zsp6_value (hα0 : 0 < α) (hα3 : α < 3) (hχ : SmoothCutoff χ)
    (H : ZsbFamily α T f F (rieszField α f)) (D : LinearisedData α T f) (hb : ZspBasic D F)
    (P : ZsbArray D F χ) (hP : ZsbRegular P) (hz : ZspBack D P)
    {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 1 ≤ N) {s t : ℝ}
    (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T) (y : Config N) :
    (N : ℝ)⁻¹ * (∑ i : Fin N, ∑ j : Fin N, if i < j then
        (zspG D P R hR N hN s t (D.Φ 0 s (y i)) (D.Φ 0 s (y j)) +
          fderiv ℝ (fun p : Phase × Phase => (P R hR N hN).P s t p.1 p.2)
            (D.Φ 0 s (y i), D.Φ 0 s (y j))
            (fderiv ℝ (fun y' : Phase => D.Φ 0 s y') (y i)
              (0, RieszChaos.rieszAcceleration α y i - RieszChaos.rieszField α f s (RieszChaos.position (y i))),
             fderiv ℝ (fun y' : Phase => D.Φ 0 s y') (y j)
              (0, RieszChaos.rieszAcceleration α y j - RieszChaos.rieszField α f s (RieszChaos.position (y j)))))
        else 0)
    = beErr α (F N) s (zspPhys D P R hR N hN s t) N y
      - pairKernelAverage (bKernel (regularisedLinearisedKernel α χ R (F N)) s) y
      - kernelPairing (vlasovMeasure (F N) 0) ((P R hR N hN).P s t)
          (pulledBackKernel α (F N) D.Φ s)
      + pairKernelAverage (zspQuad D P R hR N hN s t) y
      + zspMism D P R hR N hN s t y := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [H.hT]⟩
  have hs' := hs
  have : IsFiniteMeasure (vlasovMeasure (F N) s) := by
    unfold vlasovMeasure
    exact isFiniteMeasure_withDensity_ofReal (H.prob N s hs').2.1.hasFiniteIntegral
  have : IsFiniteMeasure (vlasovMeasure (F N) 0) := by
    unfold vlasovMeasure
    exact isFiniteMeasure_withDensity_ofReal (H.prob N 0 h0).2.1.hasFiniteIntegral
  have hmp : MeasurePreserving (D.Φ 0 s) (vlasovMeasure (F N) s) (vlasovMeasure (F N) 0) :=
    hb.push N hN s hs' 0 h0
  have hinv : ∀ u, D.Φ s 0 (D.Φ 0 s u) = u := fun u => D.frame.characteristics.inverse hs' h0 u
  have hΨ' : Measurable (D.Φ s 0) := (D.frame.pushes_measure s hs').measurable
  obtain ⟨M, _, hM⟩ := hb.deriv
  have hΨC : ContDiff ℝ 1 (D.Φ 0 s) := (hM s hs').1
  obtain ⟨C, hC0, hC⟩ := hP.2.1 R hR (1/16 : ℝ) (by norm_num) (by norm_num)
  have hb2 := hC N hN s hs' t ht
  dsimp only at hb2
  have hP0C : ContDiff ℝ 1 (fun p : Phase × Phase => (P R hR N hN).P s t p.1 p.2) := hb2.1
  obtain ⟨_, _, hPm, _⟩ := zsp6_P_bound hP hR hN hs' ht
  have hKm := zsp6_reglin_meas (α := α) hχ hR (H.score_meas N hN s hs')
    (zsp6_density_meas (H.smooth N s hs').continuous)
  have hLm := zsp6_lin_meas (H.score_meas N hN s hs') (H.field_meas N hN s hs')
  have hsymP0 : ∀ x y', (P R hR N hN).P s t x y' = (P R hR N hN).P s t y' x :=
    fun x y' => (P R hR N hN).symmetric s hs' t ht x y'
  have hint1 : ∀ x x', Integrable (fun v => (P R hR N hN).P s t (D.Φ 0 s v) (D.Φ 0 s x') *
      linearisedKernel α (F N) s v x) (vlasovMeasure (F N) s) :=
    fun x x' => zsp6_int_zPh_lin hα0 hα3 H hb hP hR hN hs' ht x x'
  have hint2 : ∀ x x', Integrable (fun v => (P R hR N hN).P s t (D.Φ 0 s v) (D.Φ 0 s x') *
      regularisedLinearisedKernel α χ R (F N) s v x) (vlasovMeasure (F N) s) :=
    fun x x' => zsp6_int_zPh_reg hα0 hα3 hχ H hb hP hR hN hs' ht x x'
  have hint : Integrable (fun p : Phase × Phase => (P R hR N hN).P s t p.1 p.2 *
      linearisedKernel α (F N) s (D.Φ s 0 p.1) (D.Φ s 0 p.2))
      ((vlasovMeasure (F N) 0).prod (vlasovMeasure (F N) 0)) :=
    ((hz R hR N hN t ht).2.2 s hs').2.1
  have hpair : kernelPairing (vlasovMeasure (F N) 0) ((P R hR N hN).P s t)
      (pulledBackKernel α (F N) D.Φ s) =
      ∫ p : Phase × Phase, zspPhys D P R hR N hN s t p.1 p.2 *
        linearisedKernel α (F N) s p.1 p.2 ∂((vlasovMeasure (F N) s).prod (vlasovMeasure (F N) s)) :=
    zsp6_pair_transport hmp hinv (linearisedKernel α (F N) s) ((P R hR N hN).P s t)
      (zsp6_lin_meas (H.score_meas N hN s hs') (H.field_meas N hN s hs')) hPm hΨ' hint
  set zPh := zspPhys D P R hR N hN s t with hzPh
  set RL := regularisedLinearisedKernel α χ R (F N) s with hRL
  set Lin := linearisedKernel α (F N) s with hLin
  have hzsym : ∀ x y', zPh x y' = zPh y' x := fun x y' => hsymP0 _ _
  have hzPhz : zPh = fun v w => (P R hR N hN).P s t (D.Φ 0 s v) (D.Φ 0 s w) := rfl
  have hQC : ContDiff ℝ 1 (fun p : Phase × Phase => zPh p.1 p.2) :=
    hP0C.comp ((hΨC.comp contDiff_fst).prodMk (hΨC.comp contDiff_snd))
  have hterm : ∀ i j : Fin N, (if i < j then
      (zspG D P R hR N hN s t (D.Φ 0 s (y i)) (D.Φ 0 s (y j)) +
        fderiv ℝ (fun p : Phase × Phase => (P R hR N hN).P s t p.1 p.2)
          (D.Φ 0 s (y i), D.Φ 0 s (y j))
          (fderiv ℝ (fun y' : Phase => D.Φ 0 s y') (y i)
            (0, RieszChaos.rieszAcceleration α y i - RieszChaos.rieszField α f s (RieszChaos.position (y i))),
           fderiv ℝ (fun y' : Phase => D.Φ 0 s y') (y j)
            (0, RieszChaos.rieszAcceleration α y j - RieszChaos.rieszField α f s (RieszChaos.position (y j)))))
      else 0)
    = (if i < j then (-zsp6Q1 RL y i j + zspQuad D P R hR N hN s t (y i) (y j)
        + zsp6Q3 α (F N) s zPh y i j
        + (biF α (F N) s zPh y i j + biF α (F N) s zPh y j i)
        + zsp6Q5 zPh y (fun x => rieszField α (F N) s x) (fun x => rieszField α f s x) i j) else 0) := by
    intro i j
    split_ifs with h
    · exact zsp6_pair_value hmp hinv (linearisedKernel α (F N) s) RL ((P R hR N hN).P s t) zPh hzPhz hKm hPm hΨ'
        hsymP0 hP0C hΨC hint1 hint2 (y i) (y j) (RieszChaos.rieszAcceleration α y i)
        (RieszChaos.rieszAcceleration α y j) (rieszField α (F N) s (RieszChaos.position (y i)))
        (rieszField α (F N) s (RieszChaos.position (y j)))
        (RieszChaos.rieszField α f s (RieszChaos.position (y i)))
        (RieszChaos.rieszField α f s (RieszChaos.position (y j)))
    · rfl
  have hQ3 : ∀ i j : Fin N, zsp6Q3 α (F N) s zPh y i j =
      biPL α (F N) s zPh (y i) (y j) + biPL α (F N) s zPh (y j) (y i) := by
    intro i j
    have hA' : ∫ v, linearisedKernel α (F N) s v (y i) * zPh v (y j)
        ∂(vlasovMeasure (F N) s) = ∫ u, zPh (y j) u * linearisedKernel α (F N) s u (y i)
        ∂(vlasovMeasure (F N) s) := by
      congr 1; funext v; rw [hzsym v (y j), mul_comm]
    simp only [zsp6Q3, biPL]
    rw [hA']
    ring
  have hsum34 : (∑ i : Fin N, ∑ j : Fin N, (if i < j then
        (biPL α (F N) s zPh (y i) (y j) + biPL α (F N) s zPh (y j) (y i)) +
          (biF α (F N) s zPh y i j + biF α (F N) s zPh y j i) else 0))
      = (∑ i : Fin N, ∑ j : Fin N, if i < j then zsp6Q3 α (F N) s zPh y i j else 0)
        + (∑ i : Fin N, ∑ j : Fin N, if i < j then
          (biF α (F N) s zPh y i j + biF α (F N) s zPh y j i) else 0) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i < j
    · simp only [if_pos h, hQ3 i j]
    · simp only [if_neg h, add_zero]
  have halg := zsp6_alg (α := α) (g := F N) (s := s) (P0 := zPh) hzsym y
  rw [hsum34] at halg
  have hpair' := hpair
  have hB : pairKernelAverage (bKernel (regularisedLinearisedKernel α χ R (F N)) s) y =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, if i < j then
        zsp6Q1 (regularisedLinearisedKernel α χ R (F N) s) y i j else 0 := rfl
  have hC : pairKernelAverage (zspQuad D P R hR N hN s t) y = (N : ℝ)⁻¹ *
      ∑ i : Fin N, ∑ j : Fin N, if i < j then zspQuad D P R hR N hN s t (y i) (y j) else 0 := rfl
  have hM : zspMism D P R hR N hN s t y = (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, if i < j then
      zsp6Q5 zPh y (fun x => rieszField α (F N) s x) (fun x => rieszField α f s x) i j else 0 := by
    unfold zspMism
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · exact zsp6_mism_grad hQC hzsym (y i) (y j) _ _
    · rfl
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm i j]
  rw [zsp6_sum5 (fun i j => zsp6Q1 (regularisedLinearisedKernel α χ R (F N) s) y i j)
    (fun i j => zspQuad D P R hR N hN s t (y i) (y j)) (fun i j => zsp6Q3 α (F N) s zPh y i j)
    (fun i j => biF α (F N) s zPh y i j + biF α (F N) s zPh y j i)
    (fun i j => zsp6Q5 zPh y (fun x => rieszField α (F N) s x) (fun x => rieszField α f s x) i j)]
  linear_combination hB - hC - hM + hpair' + halg

end RieszChaos.ProofsB
