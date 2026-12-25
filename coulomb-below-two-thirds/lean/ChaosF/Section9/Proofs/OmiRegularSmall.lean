module

public import ChaosF.Section9.Proofs.OmiBounded
public import ChaosF.Section9.LongDefs

/-! # Bounded-set work summed over a family of small components -/

@[expose] public section

namespace ChaosF.Proofs

open S9 MeasureTheory Set Classical

lemma omi_regular_small_kernel_cont {N : ℕ} (hN : 2 ≤ N) (E : Env)
    (hζ : Cutoff E.ζ) (Z : ℝ → Config N) (hz : E.Solution Z) (i j : Fin N) :
    Continuous (fun u => E.K N ((Z u i).1 - (Z u j).1)) := by
  have hZ : Continuous Z := continuous_iff_continuousAt.mpr fun u => (hz.2 u).continuousAt
  have hpos (k : Fin N) : Continuous fun u => (Z u k).1 := ((continuous_apply k).comp hZ).fst
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hε : 0 < E.ε N := Real.rpow_pos_of_pos hn _
  by_cases hij : i = j
  · subst j
    simp only [sub_self]
    exact continuous_const
  · refine continuous_iff_continuousAt.mpr fun u => ?_
    let X := fun v => (Z v i).1 - (Z v j).1
    have hX : Continuous X := (hpos i).sub (hpos j)
    have hne : X u ≠ 0 := sub_ne_zero.mpr (hz.1 u i j hij)
    exact (coreForce_contAt hζ.smooth.continuousOn hε hne).comp hX.continuousAt

lemma omi_regular_small_pair_cont {N : ℕ} (hN : 2 ≤ N) (E : Env)
    (hζ : Cutoff E.ζ) (Z : ℝ → Config N) (hz : E.Solution Z) (i j : Fin N) :
    Continuous (fun u => Fω E (Z u) i j) := by
  have hZ : Continuous Z := continuous_iff_continuousAt.mpr fun u => (hz.2 u).continuousAt
  have hc (k : Fin N) := (continuous_apply k).comp hZ
  unfold Fω
  exact (continuous_const.mul (omi_regular_small_kernel_cont hN E hζ Z hz i j).norm).mul
    (continuous_const.min (((hc i).fst.sub (hc j).fst).norm.add ((hc i).snd.sub (hc j).snd).norm))

lemma omi_regular_small_ext {N : ℕ} (hN : 2 ≤ N) (E : Env)
    (hζ : Cutoff E.ζ) (Z : ℝ → Config N) (hz : E.Solution Z) (B : Finset (Fin N))
    {a b : ℝ} (hab : a ≤ b) :
    (∫ u in a..b, ∑ i ∈ B, ‖charge N • ∑ j ∈ Finset.univ.filter (fun j => j ∉ B),
      E.K N ((Z u i).1 - (Z u j).1)‖) ≤
    (∫ u in a..b, ∑ i ∈ B, ∑ j ∈ Finset.univ.filter (fun j => j ∉ B),
      charge N * ‖E.K N ((Z u i).1 - (Z u j).1)‖) := by
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hc := omi_regular_small_kernel_cont hN E hζ Z hz
  apply intervalIntegral.integral_mono_on hab
  · exact (continuous_finsetSum _ fun i _ =>
      ((continuous_finsetSum _ fun j _ => hc i j).const_smul (charge N)).norm).intervalIntegrable a b
  · exact (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_const.mul (hc i j).norm).intervalIntegrable a b
  · intro u _
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_smul, Real.norm_of_nonneg hq, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) hq

theorem omi_regular_small (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ E : Env, Cutoff E.ζ → BetaRange E.β →
      ∀ N ≥ N₀, 2 ≤ N → ∀ Z : ℝ → Config N, E.Solution Z →
      ∀ a b : ℝ, a ≤ b → b ≤ a+1 → ∀ F : Finset (Finset (Fin N)), (∀ B ∈ F, B.card ≤ m) →
      ∀ R A : ℝ, (∑ B ∈ F, (B.card:ℝ)) ≤ R →
      (∫ u in a..b, ∑ B ∈ F, ∑ i ∈ B, ∑ j ∈ Finset.univ.filter (fun j => j ∉ B),
        charge N * ‖E.K N ((Z u i).1-(Z u j).1)‖) ≤ A →
      (∫ u in a..b, ∑ B ∈ F, ∑ i ∈ B, ∑ j ∈ B.filter (fun j => i < j), Fω E (Z u) i j) ≤
        C * logScale N * (2*R*(charge N/E.ε N)+Real.sqrt (charge N/E.ε N)*A) := by
  obtain ⟨C, hC, N₀, hbound⟩ := omi_bounded_set m
  refine ⟨C, hC, N₀, ?_⟩
  intro E hζ hβ N hN₀ hN Z hz a b hab hb F hm R A hR hA
  let p := charge N / E.ε N
  let s := Real.sqrt p
  let M := C * logScale N
  let e (B : Finset (Fin N)) (u : ℝ) :=
    ∑ i ∈ B, ∑ j ∈ Finset.univ.filter (fun j => j ∉ B),
      charge N * ‖E.K N ((Z u i).1-(Z u j).1)‖
  let w (B : Finset (Fin N)) (u : ℝ) :=
    ∑ i ∈ B, ∑ j ∈ B.filter (fun j => i < j), Fω E (Z u) i j
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hε : 0 < E.ε N := Real.rpow_pos_of_pos hn _
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hp : 0 ≤ p := div_nonneg hq hε.le
  have hs : 0 ≤ s := Real.sqrt_nonneg p
  have hM : 0 ≤ M := mul_nonneg hC.le (zero_le_one.trans (st_logScale_one hN))
  have he (B : Finset (Fin N)) : IntervalIntegrable (e B) volume a b :=
    (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_const.mul (omi_regular_small_kernel_cont hN E hζ Z hz i j).norm).intervalIntegrable a b
  have hw (B : Finset (Fin N)) : IntervalIntegrable (w B) volume a b :=
    (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      omi_regular_small_pair_cont hN E hζ Z hz i j).intervalIntegrable a b
  have hB (B : Finset (Fin N)) (hBF : B ∈ F) :
      (∫ u in a..b, w B u) ≤ M * (2*(B.card:ℝ)*p+s*(∫ u in a..b, e B u)) := by
    by_cases hB : B = ∅
    · subst B
      simp [w, e]
    · have hcard : (1 : ℝ) ≤ B.card := by
        exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hB)
      have heB := omi_regular_small_ext hN E hζ Z hz B hab
      have h := hbound E hζ hβ N hN₀ hN Z hz a b hab hb B (hm B hBF) (∫ u in a..b, e B u) heB
      refine h.trans (mul_le_mul_of_nonneg_left ?_ hM)
      change p + s * (∫ u in a..b, e B u) + p * (b-a) ≤
        2*(B.card:ℝ)*p + s * (∫ u in a..b, e B u)
      have ht : b-a ≤ 1 := by linarith only [hb]
      nlinarith only [mul_le_mul_of_nonneg_left ht hp, mul_le_mul_of_nonneg_right hcard hp]
  change (∫ u in a..b, ∑ B ∈ F, w B u) ≤ M * (2*R*p+s*A)
  change (∫ u in a..b, ∑ B ∈ F, e B u) ≤ A at hA
  rw [intervalIntegral.integral_finsetSum (fun B _ => hw B)]
  rw [intervalIntegral.integral_finsetSum (fun B _ => he B)] at hA
  calc
    _ ≤ ∑ B ∈ F, M * (2*(B.card:ℝ)*p+s*(∫ u in a..b, e B u)) := Finset.sum_le_sum hB
    _ = M * (2*(∑ B ∈ F, (B.card:ℝ))*p+s*(∑ B ∈ F, ∫ u in a..b, e B u)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR (by norm_num)) hp)
        (mul_le_mul_of_nonneg_left hA hs)) hM

end ChaosF.Proofs
