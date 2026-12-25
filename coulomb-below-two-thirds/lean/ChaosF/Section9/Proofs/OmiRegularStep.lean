module

public import ChaosF.Section9.Proofs.OmiRegularLarge
public import ChaosF.Section9.Proofs.OmiRegularForce
public import ChaosF.Section9.Proofs.OmiRegularMeas
public import ChaosF.Setting.Sanity

/-! # Small and exceptional regular components in a single step -/

@[expose] public section

namespace ChaosF.Proofs

open S9 Set MeasureTheory Classical

private lemma omi_regular_step_nonneg (N : ℕ) : 0 ≤ charge N := by
  unfold charge
  positivity

lemma omi_regular_step_ext {N : ℕ} (hN : 2 ≤ N) (E : Env) (hζ : Cutoff E.ζ)
    (Z : ℝ → Config N) (hZ : E.Solution Z) (I : Step N) (hab : I.a ≤ I.b)
    (hd : dm N ≤ I.d) {Λ : ℝ} {m₁ : ℕ} (S : Finset (Fin N)) (hS : I.IsList Z Λ m₁ S)
    (m : ℕ) {A B : ℝ} (hA : 0 ≤ A)
    (hfar : ∀ i, (∫ u in I.a..I.b, ∑ j ∈ Finset.univ.filter
      (fun j => j ≠ i ∧ dm N ≤ ‖(Z u i).1-(Z u j).1‖),
      charge N * ‖E.K N ((Z u i).1-(Z u j).1)‖) ≤ A)
    (hmix : (∫ u in I.a..I.b, ∑ i ∈ I.J, ∑ j ∈ Finset.univ.filter
      (fun j => j ∉ I.J ∧ ‖(Z u i).1-(Z u j).1‖ ≤ dm N),
      charge N * ‖E.K N ((Z u i).1-(Z u j).1)‖) ≤ B) :
    (∫ u in I.a..I.b, ∑ C ∈ ((Sᶜ \ I.J).image (I.regComp Z)).filter (fun C => C.card ≤ m),
      ∑ i ∈ C, ∑ j ∈ Finset.univ.filter (fun j => j ∉ C),
        charge N * ‖E.K N ((Z u i).1-(Z u j).1)‖) ≤ Λ * I.P * A + B := by
  let F := ((Sᶜ \ I.J).image (I.regComp Z)).filter (fun C => C.card ≤ m)
  let f (u : ℝ) (i j : Fin N) := charge N * ‖E.K N ((Z u i).1-(Z u j).1)‖
  let e := fun u => ∑ C ∈ F, ∑ i ∈ C, ∑ j ∈ Finset.univ.filter (fun j => j ∉ C), f u i j
  let far (u : ℝ) (i : Fin N) := ∑ j ∈ Finset.univ.filter
    (fun j => j ≠ i ∧ dm N ≤ ‖(Z u i).1-(Z u j).1‖), f u i j
  let q := fun u => ∑ i ∈ I.J, ∑ j ∈ Finset.univ.filter
    (fun j => j ∉ I.J ∧ ‖(Z u i).1-(Z u j).1‖ ≤ dm N), f u i j
  have hf (u : ℝ) (i j : Fin N) : 0 ≤ f u i j :=
    mul_nonneg (omi_regular_step_nonneg N) (norm_nonneg _)
  have hsym (u : ℝ) (i j : Fin N) : f u i j = f u j i := by
    unfold f Env.K
    rw [← neg_sub (Z u i).1 (Z u j).1, coreForce_neg, norm_neg]
  have hc := omi_regular_F_cont hN E hζ Z hZ
  have hIe : IntervalIntegrable e volume I.a I.b :=
    (continuous_finsetSum _ fun C _ => continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => hc i j).intervalIntegrable _ _
  have hIfar (i : Fin N) : IntervalIntegrable (fun u => far u i) volume I.a I.b := by
    have h := omi_regular_meas E Z hZ I.a I.b {i} Finset.univ (fun i j => j ≠ i)
      (fun r d : ℝ => d ≤ r) (measurableSet_Ici (a := dm N)) f hc
    simpa only [Finset.sum_singleton] using h
  have hIq : IntervalIntegrable q volume I.a I.b :=
    omi_regular_meas E Z hZ I.a I.b I.J Finset.univ (fun _ j => j ∉ I.J)
      (fun r d : ℝ => r ≤ d) (measurableSet_Iic (a := dm N)) f hc
  have hIf : IntervalIntegrable (fun u => ∑ i ∈ Sᶜ \ I.J, far u i) volume I.a I.b := by
    have h := IntervalIntegrable.sum (s := Sᶜ \ I.J) (f := fun i u => far u i) fun i _ => hIfar i
    have heq : (∑ i ∈ Sᶜ \ I.J, fun u => far u i) = fun u => ∑ i ∈ Sᶜ \ I.J, far u i :=
      funext fun u => Finset.sum_apply u _ _
    rw [← heq]
    exact h
  have hcmp := intervalIntegral.integral_mono_on hab hIe (hIf.add hIq) (fun u hu =>
    omi_regular_force I Z S hS m u hu hd (f u) (hf u) (hsym u))
  rw [intervalIntegral.integral_add hIf hIq, intervalIntegral.integral_finsetSum (fun i _ => hIfar i)] at hcmp
  have hcount : ((Sᶜ \ I.J).card : ℝ) ≤ Λ * I.P :=
    (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)).trans hS.missing
  have hfar' : (∑ i ∈ Sᶜ \ I.J, ∫ u in I.a..I.b, far u i) ≤ Λ * I.P * A := by
    calc
      _ ≤ ∑ _i ∈ Sᶜ \ I.J, A := Finset.sum_le_sum fun i _ => hfar i
      _ = ((Sᶜ \ I.J).card : ℝ) * A := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcount hA
  exact hcmp.trans (add_le_add hfar' hmix)

theorem omi_regular_step (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ E : Env, Cutoff E.ζ → BetaRange E.β →
      ∀ N ≥ N₀, 2 ≤ N → ∀ Z : ℝ → Config N, E.Solution Z → ∀ I : Step N,
      I.a ≤ I.b → I.b ≤ I.a+1 → dm N ≤ I.d →
      ∀ (Λ : ℝ) (m₁ : ℕ) (S Ex : Finset (Fin N)), I.IsList Z Λ m₁ S →
      (∀ i, i ∉ I.J → i ∉ Ex → (I.regComp Z i).card ≤ m) →
      ∀ A B : ℝ, 0 ≤ A →
      (∀ i, (∫ u in I.a..I.b, ∑ j ∈ Finset.univ.filter
        (fun j => j ≠ i ∧ dm N ≤ ‖(Z u i).1-(Z u j).1‖),
        charge N * ‖E.K N ((Z u i).1-(Z u j).1)‖) ≤ A) →
      (∫ u in I.a..I.b, ∑ i ∈ I.J, ∑ j ∈ Finset.univ.filter
        (fun j => j ∉ I.J ∧ ‖(Z u i).1-(Z u j).1‖ ≤ dm N),
        charge N * ‖E.K N ((Z u i).1-(Z u j).1)‖) ≤ B →
      (∫ u in I.a..I.b, ∑ i ∈ Sᶜ \ I.J, ∑ j ∈ (Sᶜ \ I.J).filter
        (fun j => i < j ∧ ‖(Z u i).1-(Z u j).1‖ < dm N), Fω E (Z u) i j) ≤
        C * logScale N * (2*(Λ*I.P)*(charge N/E.ε N) +
          Real.sqrt (charge N/E.ε N)*(Λ*I.P*A+B)) +
        ∫ u in I.a..I.b, ∑ i ∈ Ex \ I.J, ∑ j ∈ (Ex \ I.J).filter
          (fun j => i < j ∧ ‖(Z u i).1-(Z u j).1‖ < dm N), Fω E (Z u) i j := by
  obtain ⟨C, hC, N₀, hs⟩ := omi_regular_small m
  refine ⟨C, hC, N₀, ?_⟩
  intro E hζ hβ N hN₀ hN Z hZ I hab hb hd Λ m₁ S Ex hS hEx A B hA hfar hmix
  let F := ((Sᶜ \ I.J).image (I.regComp Z)).filter (fun C => C.card ≤ m)
  let f (u : ℝ) (i j : Fin N) := Fω E (Z u) i j
  let cl (X : Finset (Fin N)) (u : ℝ) := ∑ i ∈ X \ I.J, ∑ j ∈ (X \ I.J).filter
    (fun j => i < j ∧ ‖(Z u i).1-(Z u j).1‖ < dm N), f u i j
  let w (u : ℝ) := ∑ C ∈ F, ∑ i ∈ C, ∑ j ∈ C.filter (fun j => i < j), f u i j
  have hf (u : ℝ) (i j : Fin N) : 0 ≤ f u i j := by
    unfold f Fω
    exact mul_nonneg (mul_nonneg (omi_regular_step_nonneg N) (norm_nonneg _))
      (le_min zero_le_one (add_nonneg (norm_nonneg _) (norm_nonneg _)))
  have hc := omi_regular_Fω_cont hN E hζ Z hZ
  have hIcl (X : Finset (Fin N)) : IntervalIntegrable (cl X) volume I.a I.b :=
    omi_regular_meas E Z hZ I.a I.b (X \ I.J) (X \ I.J) (fun i j => i < j)
      (fun r d : ℝ => r < d) (measurableSet_Iio (a := dm N)) f hc
  have hIw : IntervalIntegrable w volume I.a I.b :=
    (continuous_finsetSum _ fun C _ => continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => hc i j).intervalIntegrable _ _
  have hcmp := intervalIntegral.integral_mono_on hab (hIcl Sᶜ) (hIw.add (hIcl Ex))
    (fun u hu => omi_regular_large I Z S hS m Ex hEx u hu hd (f u) (hf u))
  rw [intervalIntegral.integral_add hIw (hIcl Ex)] at hcmp
  have hcard : (∑ B ∈ F, (B.card : ℝ)) ≤ Λ * I.P :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun B _ _ => Nat.cast_nonneg B.card)).trans
      (omi_regular_comp_card I Z S hS)
  have hext := omi_regular_step_ext hN E hζ Z hZ I hab hd S hS m hA hfar hmix
  have hsmall := hs E hζ hβ N hN₀ hN Z hZ I.a I.b hab hb F
    (fun C hC => (Finset.mem_filter.mp hC).2) (Λ * I.P) (Λ * I.P * A + B) hcard hext
  exact hcmp.trans (add_le_add hsmall le_rfl)

end ChaosF.Proofs
