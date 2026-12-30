module

public import RieszChaos.ProofsB.Cut.PairRows

@[expose] public section
namespace RieszChaos.ProofsB
open Filter MeasureTheory Set

/-- The joint integrability argument also applies if the pairs share labels. -/
theorem cut_pair_joint (D : CutTrial) (n N : ℕ) (s : ℝ) (hn : 1 ≤ N)
    (hs : s ∈ Icc 0 D.T) (w : ℝ → ℝ) (hw : Measurable w) (hw' : ∀ t, |w t| ≤ 1)
    (i j k l : Fin N) (hij : i < j) (hkl : k < l)
    (he : ∀ a b, a < b → Integrable
      (fun Z => (∫ t in (0:ℝ)..signH D.row N, |cut_raw D n N s a b t Z|)^2)
      (productLaw (D.F N) s N)) :
    let L : Fin 2 → ℝ → Config N → ℝ := ![cut_raw D n N s i j,cut_raw D n N s k l]
    Integrable (fun q : Config N × (Fin 2 → ℝ) => ∏ e, w (q.2 e) * L e (q.2 e) q.1)
      ((productLaw (D.F N) s N).prod (cut_timeLaw (signH D.row N) 2)) := by
  let a : Fin 2 → Fin N := ![i,k]
  let b : Fin 2 → Fin N := ![j,l]
  have hab (e : Fin 2) : a e < b e := by fin_cases e; exact hij; exact hkl
  let L := fun e => cut_raw D n N s (a e) (b e)
  let μ := productLaw (D.F N) s N
  let : SFinite μ := by unfold μ productLaw productMeasure; infer_instance
  have h := cut_triple_joint (h := signH D.row N) (μ := μ) L w (fun _ _ => 1)
    (fun e => cut_triple_raw_measurable D n N s hn
      (cut_triple_symbol_continuous D N hn).measurable _ _) hw
    (fun _ => measurable_const) hw' (by simp)
  have hh : 0 ≤ signH D.row N := (lengthScale_pos _ hn).le
  have hsect (e : Fin 2) (Z : Config N) :
      Integrable (fun t => |L e t Z|) (volume.restrict (Ioc 0 (signH D.row N))) := by
    have hc := (cut_triple_raw_continuousOn D n N hn s hs _ _ (hab e).ne Z
      (cut_triple_symbol_continuous D N hn)).abs
    have hi : IntervalIntegrable (fun t => |L e t Z|) volume 0 (signH D.row N) :=
      ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hh] using hc)
    exact hi.1
  have hsq (e : Fin 2) :
      Integrable (fun Z => (∫ t in Ioc 0 (signH D.row N), |L e t Z|)^2) μ := by
    simpa only [L,μ,intervalIntegral.integral_of_le hh] using he _ _ (hab e)
  simpa [L,μ,Fin.prod_univ_two,a,b] using h hsect hsq

end RieszChaos.ProofsB
