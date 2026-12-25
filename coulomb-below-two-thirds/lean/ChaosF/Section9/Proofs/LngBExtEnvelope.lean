module

public import ChaosF.Section9.LongDefs
public import ChaosF.Section9.Proofs.OmiMixedInt

/-! # Part F, Section 9: the exterior integrable envelope on an old block (L10182–10204) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (sc eb)
open S9 (xr)
open Set MeasureTheory Classical

noncomputable def lngB_ext_env {N : ℕ} (E : Env) (Z : ℝ → Config N)
    (B U : Finset (Fin N)) (u : ℝ) : ℝ :=
  (∑ i ∈ U, ∑ j ∈ Finset.univ.filter (fun j => j ∉ U),
    charge N * ‖E.K N ((Z u i).1 - (Z u j).1)‖) +
  ∑ i ∈ B \ U, ∑ j ∈ Finset.univ.filter (fun j => j ∉ U ∧
      ‖(Z u i).1 - (Z u j).1‖ ≤ sc eb N ∧ sc xr N ≤ ‖(Z u i).2 - (Z u j).2‖),
    charge N * ‖E.K N ((Z u i).1 - (Z u j).1)‖

theorem lngB_ext_env_nonneg {N : ℕ} (E : Env) (Z : ℝ → Config N)
    (B U : Finset (Fin N)) (u : ℝ) : 0 ≤ lngB_ext_env E Z B U u := by
  have h (i j : Fin N) : 0 ≤ charge N * ‖E.K N ((Z u i).1 - (Z u j).1)‖ := by
    unfold charge
    positivity
  exact add_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => h i j)
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => h i j)

private lemma lngB_ext_env_cont {N : ℕ} (hN : 2 ≤ N) (E : Env) (hζ : Cutoff E.ζ)
    (Z : ℝ → Config N) (hz : E.Solution Z) (i j : Fin N) :
    Continuous (fun u => charge N * ‖E.K N ((Z u i).1 - (Z u j).1)‖) := by
  have hZ : Continuous Z := continuous_iff_continuousAt.mpr fun u => (hz.2 u).continuousAt
  have hpos (k : Fin N) : Continuous fun u => (Z u k).1 := ((continuous_apply k).comp hZ).fst
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hε : 0 < E.ε N := Real.rpow_pos_of_pos hn _
  refine continuous_const.mul (Continuous.norm ?_)
  by_cases hij : i = j
  · subst j
    simp only [sub_self]
    exact continuous_const
  · refine continuous_iff_continuousAt.mpr fun u => ?_
    let X := fun v => (Z v i).1 - (Z v j).1
    have hX : Continuous X := (hpos i).sub (hpos j)
    have hne : X u ≠ 0 := sub_ne_zero.mpr (hz.1 u i j hij)
    exact (coreForce_contAt hζ.smooth.continuousOn hε hne).comp hX.continuousAt

theorem lngB_ext_env_old_int {N : ℕ} (hN : 2 ≤ N) (E : Env) (hζ : Cutoff E.ζ)
    (Z : ℝ → Config N) (hz : E.Solution Z) (U : Finset (Fin N)) (a b : ℝ) :
    IntervalIntegrable (fun u => ∑ i ∈ U, ∑ j ∈ Finset.univ.filter (fun j => j ∉ U),
      charge N * ‖E.K N ((Z u i).1 - (Z u j).1)‖) volume a b :=
  (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    lngB_ext_env_cont hN E hζ Z hz i j).intervalIntegrable a b

theorem lngB_ext_env_regular_int {N : ℕ} (hN : 2 ≤ N) (E : Env) (hζ : Cutoff E.ζ)
    (Z : ℝ → Config N) (hz : E.Solution Z) (B U : Finset (Fin N)) (a b : ℝ) :
    IntervalIntegrable (fun u => ∑ i ∈ B \ U, ∑ j ∈ Finset.univ.filter (fun j => j ∉ U ∧
      ‖(Z u i).1 - (Z u j).1‖ ≤ sc eb N ∧ sc xr N ≤ ‖(Z u i).2 - (Z u j).2‖),
        charge N * ‖E.K N ((Z u i).1 - (Z u j).1)‖) volume a b := by
  let P := fun i j u => j ∉ U ∧ ‖(Z u i).1 - (Z u j).1‖ ≤ sc eb N ∧
    sc xr N ≤ ‖(Z u i).2 - (Z u j).2‖
  have hZ : Continuous Z := continuous_iff_continuousAt.mpr fun u => (hz.2 u).continuousAt
  have hphase (i : Fin N) := (continuous_apply i).comp hZ
  have hr (i j : Fin N) : MeasurableSet {u | ‖(Z u i).1 - (Z u j).1‖ ≤ sc eb N} :=
    (isClosed_le (((hphase i).fst.sub (hphase j).fst).norm) continuous_const).measurableSet
  have hw (i j : Fin N) : MeasurableSet {u | sc xr N ≤ ‖(Z u i).2 - (Z u j).2‖} :=
    (isClosed_le continuous_const (((hphase i).snd.sub (hphase j).snd).norm)).measurableSet
  have hp (i j : Fin N) : MeasurableSet {u | P i j u} := by
    by_cases hj : j ∈ U
    · simp [P, hj]
    · have he : {u | P i j u} = {u | ‖(Z u i).1 - (Z u j).1‖ ≤ sc eb N} ∩
          {u | sc xr N ≤ ‖(Z u i).2 - (Z u j).2‖} := by
        ext u
        simp [P, hj]
      rw [he]
      exact (hr i j).inter (hw i j)
  refine intervalIntegrable_iff.mpr (integrable_finsetSum _ fun i _ => ?_)
  simp only [Finset.sum_filter]
  refine integrable_finsetSum _ fun j _ => ?_
  have h := ((lngB_ext_env_cont hN E hζ Z hz i j).intervalIntegrable (μ := volume) a b).def'
  refine (h.indicator (hp i j)).congr_fun ?_ measurableSet_uIoc
  intro u _
  by_cases hu : P i j u <;> simp [Set.indicator, P] at hu ⊢

theorem lngB_ext_env_int {N : ℕ} (hN : 2 ≤ N) (E : Env) (hζ : Cutoff E.ζ)
    (Z : ℝ → Config N) (hz : E.Solution Z) (B U : Finset (Fin N)) (a b : ℝ) :
    IntervalIntegrable (lngB_ext_env E Z B U) volume a b :=
  (lngB_ext_env_old_int hN E hζ Z hz U a b).add (lngB_ext_env_regular_int hN E hζ Z hz B U a b)

#print axioms lngB_ext_env_nonneg
#print axioms lngB_ext_env_int

end ChaosF.Proofs
