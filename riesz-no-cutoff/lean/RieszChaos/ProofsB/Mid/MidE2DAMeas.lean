module
public import RieszChaos.ProofsB.Mid.MidE2DAEval
public import RieszChaos.ProofsB.Mid.MidPrimitiveRegBound
public import RieszChaos.ProofsB.IndIntDeriv
public import RieszChaos.ProofsB.Mid.MidN8DAActual
public import RieszChaos.ProofsB.Mid.MidShiftedTripleFacts
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 512
/-- Measurability of the exact D'A sum from its measurable
two-mark inputs and discrepancy, before physical specialization. -/
theorem mid_DA_sum_measurable {N : ℕ}
    (A : Phase → Phase → Pos) (g : Phase → Phase → (Pos →L[ℝ]ℝ))
    (D1 D2 : Phase → Phase → (Pos →L[ℝ]Pos)) (Δ : Fin N → Config N → Pos)
    (hAm : Measurable (Function.uncurry A)) (hgm : Measurable (Function.uncurry g))
    (hD1m : Measurable (Function.uncurry D1)) (hD2m : Measurable (Function.uncurry D2))
    (hΔ : ∀ i,Measurable (Δ i)) :
    Measurable (fun X : Config N=>((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>
      g ((X i).1,(X i).2+(N:ℝ)⁻¹•A (X i) (X k)) (X j)
        (D1 (X i) (X k) (Δ i X)+D2 (X i) (X k) (Δ k X)))) := by
  let V (i j k : Fin N) (X : Config N) :=
    g ((X i).1,(X i).2+(N:ℝ)⁻¹•A (X i) (X k)) (X j) (D1 (X i) (X k) (Δ i X)+D2 (X i) (X k) (Δ k X))
  have hm (i j k : Fin N) : Measurable (V i j k) := by
    have hpair : Measurable (fun X : Config N=>A (X i) (X k)) := by
      change Measurable (Function.uncurry A ∘ (fun X : Config N=>(X i,X k)))
      exact hAm.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply k))
    have hip : Measurable (fun X : Config N=>((X i).1,(X i).2+(N:ℝ)⁻¹•A (X i) (X k))) :=
      (measurable_pi_apply i).fst.prodMk ((measurable_pi_apply i).snd.add ((measurable_const (a:=(N:ℝ)⁻¹)).smul hpair))
    have hg : Measurable (fun X : Config N=>g ((X i).1,(X i).2+(N:ℝ)⁻¹•A (X i) (X k)) (X j)) := hgm.comp (hip.prodMk (measurable_pi_apply j))
    have hm1 : Measurable (fun X : Config N=>D1 (X i) (X k)) := by
      change Measurable (Function.uncurry D1 ∘ (fun X : Config N=>(X i,X k)))
      exact hD1m.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply k))
    have hm2 : Measurable (fun X : Config N=>D2 (X i) (X k)) := by
      change Measurable (Function.uncurry D2 ∘ (fun X : Config N=>(X i,X k)))
      exact hD2m.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply k))
    have hδ1 : Measurable (Δ i) := hΔ i
    have hδ2 : Measurable (Δ k) := hΔ k
    have h1 : Measurable (fun X : Config N=>D1 (X i) (X k) (Δ i X)) := (continuous_fst.clm_apply continuous_snd).measurable.comp (hm1.prodMk hδ1)
    have h2 : Measurable (fun X : Config N=>D2 (X i) (X k) (Δ k X)) := (continuous_fst.clm_apply continuous_snd).measurable.comp (hm2.prodMk hδ2)
    exact (continuous_fst.clm_apply continuous_snd).measurable.comp (hg.prodMk (h1.add h2))
  change Measurable (fun X : Config N=>((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>V i j k X))
  unfold midTripleSum
  exact measurable_const.mul (Finset.measurable_sum _ (fun i _=>Finset.measurable_sum _ (fun j _=>Finset.measurable_sum _ (fun k _=>by split_ifs; exact hm i j k; exact measurable_const))))

/-- Actual D'A evaluation in the physical force discrepancy is
measurable, by the two checked phase derivative kernels of A. -/
theorem mid_E2_DA_measurable {N : ℕ} {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {sc : MidScales} (hsc : MidPhysicalScales sc N)
    {s : ℝ} (hs : s∈Icc (0:ℝ) T) :
    Measurable (midPhysicalE2Part (N:=N) α T f Φ χ sc s 3) := by
  obtain ⟨hr,hh,hh1,hc,hcB,hν,hL,hL1⟩ := hsc
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  let p := shlP T (sc.h N) α χ (sc.r N) f Φ s
  let g (i j : Phase) := fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2
  let A := n2A α f χ (sc.B N) (sc.c N) (sc.nu N) (sc.L N) s Φ
  let D1 (i k : Phase) := fderiv ℝ (fun v : Pos=>A (i.1,v) k) i.2
  let D2 (i k : Phase) := fderiv ℝ (fun v : Pos=>A i (k.1,v)) k.2
  let Δ (i : Fin N) (X : Config N) := rieszAcceleration α X i-rieszField α f s (position (X i))
  have htri (u : ℝ) (hu : u∈Icc 0 (sc.L N)) : |1-u/sc.L N| ≤ 1 := by
    rw [abs_le]; exact ⟨by have := (div_le_one hL).mpr hu.2; linarith,by have := div_nonneg hu.1 hL.le; linarith⟩
  have hmtri : Measurable (fun u : ℝ=>1-u/sc.L N) := measurable_const.sub (measurable_id.div_const _)
  obtain ⟨hAm,hD1m⟩ := mid_impulse_joint_measurable hα.1 hb hframe hχ hs hL hL1 hc hcB hν _ hmtri htri
  have hD2m := mid_second_impulse_joint_measurable hα.1 hb hframe hχ hs hL hL1 hc hcB hν _ hmtri htri
  obtain ⟨C,hC,HC⟩ := mid_primitive_reg_bound hα hb hframe hχ hr
  obtain ⟨_,_,hgm,hgb⟩ := HC s hs _ hh hh1
  have he := funext (mid_E2_DA_eval (N:=N) α T f Φ χ sc s)
  rw [he]
  have hAm' : Measurable (Function.uncurry A) := hAm
  have hgm' : Measurable (Function.uncurry g) := hgm
  have hD1m' : Measurable (Function.uncurry D1) := hD1m
  have hD2m' : Measurable (Function.uncurry D2) := hD2m
  exact mid_DA_sum_measurable A g D1 D2 Δ hAm' hgm' hD1m' hD2m' (ind_force_measurable hα hb hs')
end RieszChaos.ProofsB
