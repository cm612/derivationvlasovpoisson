module

public import ChaosF.Section9.Proofs.OmiRegularGroups
public import ChaosF.Section9.Proofs.OmiRegularMeas
public import ChaosF.Setting.Sanity

/-! # Work on the exceptional regular labels during one step -/

@[expose] public section

namespace ChaosF.Proofs

open S9 Set MeasureTheory Classical

private lemma omi_regular_exceptional_rows {N : ℕ} (Y : Finset (Fin N)) {a b k G : ℝ}
    (hY : (Y.card : ℝ) ≤ k) (hG : 0 ≤ G) (f : ℝ → Fin N → ℝ)
    (hI : ∀ i ∈ Y, IntervalIntegrable (fun u => f u i) volume a b)
    (hf : ∀ i ∈ Y, (∫ u in a..b, f u i) ≤ G) :
    (∫ u in a..b, ∑ i ∈ Y, f u i) ≤ k * G := by
  rw [intervalIntegral.integral_finsetSum hI]
  calc
    _ ≤ ∑ _i ∈ Y, G := Finset.sum_le_sum hf
    _ = (Y.card : ℝ) * G := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hY hG

theorem omi_regular_exceptional (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ E : Env, Cutoff E.ζ → BetaRange E.β →
      ∀ N ≥ N₀, 2 ≤ N → ∀ Z : ℝ → Config N, E.Solution Z → ∀ I : Step N,
      I.a ≤ I.b → I.b ≤ I.a+1 → ∀ (D : S3.Block N) (X : Finset (Fin N)),
      (∀ i, i ∉ I.J → D.grp i ⊆ I.Jᶜ) → X ⊆ I.Jᶜ → (∀ i ∈ X, (D.grp i).card ≤ m) →
      ∀ A B G W : ℝ, 0 ≤ A → 0 ≤ G → 0 ≤ W →
      (∀ i, (∫ u in I.a..I.b, ∑ j ∈ Finset.univ.filter
        (fun j => j ≠ i ∧ dm N ≤ ‖(Z u i).1-(Z u j).1‖),
        charge N * ‖E.K N ((Z u i).1-(Z u j).1)‖) ≤ A) →
      (∫ u in I.a..I.b, ∑ i ∈ I.J, ∑ j ∈ Finset.univ.filter
        (fun j => j ∉ I.J ∧ ‖(Z u i).1-(Z u j).1‖ ≤ dm N),
        charge N * ‖E.K N ((Z u i).1-(Z u j).1)‖) ≤ B →
      (∫ u in I.a..I.b, ∑ i ∈ X.biUnion D.grp, ∑ j ∈ Finset.univ.filter
        (fun j => j ∉ I.J ∧ j ∉ D.grp i ∧ ‖(Z u i).1-(Z u j).1‖ < dm N),
        charge N * ‖E.K N ((Z u i).1-(Z u j).1)‖) ≤ G →
      (∫ u in I.a..I.b, ∑ i ∈ X.biUnion D.grp, ∑ j ∈ Finset.univ.filter
        (fun j => j ∉ I.J ∧ j ∉ D.grp i ∧ ‖(Z u i).1-(Z u j).1‖ < dm N), Fω E (Z u) i j) ≤ W →
      (∫ u in I.a..I.b, ∑ i ∈ X, ∑ j ∈ X.filter
        (fun j => i < j ∧ ‖(Z u i).1-(Z u j).1‖ < dm N), Fω E (Z u) i j) ≤
        C * logScale N * (2*(X.card*(m:ℝ))*(charge N/E.ε N) +
          Real.sqrt (charge N/E.ε N)*(X.card*(m:ℝ)*A+G+B)) + W := by
  obtain ⟨C, hC, N₀, hsmall⟩ := omi_regular_small m
  refine ⟨C, hC, N₀, ?_⟩
  intro E hζ hβ N hN₀ hN Z hZ I hab hb D X hJ hX hm A B G W hA _hG _hW hfar hmix hg hw
  let F := X.image D.grp
  let Y := X.biUnion D.grp
  let R := (X.card : ℝ) * (m : ℝ)
  let r (u : ℝ) (i j : Fin N) := ‖(Z u i).1-(Z u j).1‖
  let f (u : ℝ) (i j : Fin N) := charge N * ‖E.K N ((Z u i).1-(Z u j).1)‖
  let w (u : ℝ) (i j : Fin N) := Fω E (Z u) i j
  let extF (u : ℝ) := ∑ B ∈ F, ∑ i ∈ B, ∑ j ∈ Finset.univ.filter (fun j => j ∉ B), f u i j
  let far (u : ℝ) (i : Fin N) := ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ dm N ≤ r u i j), f u i j
  let mix (u : ℝ) := ∑ i ∈ I.J, ∑ j ∈ Finset.univ.filter (fun j => j ∉ I.J ∧ r u i j ≤ dm N), f u i j
  let cross (k : ℝ → Fin N → Fin N → ℝ) (u : ℝ) (i : Fin N) :=
    ∑ j ∈ Finset.univ.filter (fun j => j ∉ I.J ∧ j ∉ D.grp i ∧ r u i j < dm N), k u i j
  let intW (u : ℝ) := ∑ B ∈ F, ∑ i ∈ B, ∑ j ∈ B.filter (fun j => i < j), w u i j
  let nearW (u : ℝ) := ∑ i ∈ X, ∑ j ∈ X.filter (fun j => i < j ∧ r u i j < dm N), w u i j
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hf₀ (u : ℝ) (i j : Fin N) : 0 ≤ f u i j := mul_nonneg hq (norm_nonneg _)
  have hw₀ (u : ℝ) (i j : Fin N) : 0 ≤ w u i j :=
    mul_nonneg (hf₀ u i j) (le_min zero_le_one (add_nonneg (norm_nonneg _) (norm_nonneg _)))
  have hsym (u : ℝ) (i j : Fin N) : f u i j = f u j i := by
    unfold f Env.K
    rw [← neg_sub (Z u i).1 (Z u j).1, coreForce_neg, norm_neg]
  have hgroup (u : ℝ) := omi_regular_groups D I.J X hJ hX m hm (f u) (w u) (hf₀ u) (hsym u)
    (hw₀ u) (fun i j => r u i j < dm N) (fun i j h => by
      change ‖(Z u j).1 - (Z u i).1‖ < dm N
      rw [norm_sub_rev]
      exact h)
  obtain ⟨_, hFcard, hYcard, _, _⟩ := hgroup I.a
  have hY' : (Y.card : ℝ) ≤ R := by dsimp only [Y, R]; exact_mod_cast hYcard
  have hF' : (∑ B ∈ F, (B.card : ℝ)) ≤ R := by dsimp only [F, R]; exact_mod_cast hFcard
  have hc := omi_regular_F_cont hN E hζ Z hZ
  have hcω := omi_regular_Fω_cont hN E hζ Z hZ
  have hIext : IntervalIntegrable extF volume I.a I.b :=
    (continuous_finsetSum _ fun B _ => continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => hc i j).intervalIntegrable _ _
  have hIfar (S : Finset (Fin N)) :
      IntervalIntegrable (fun u => ∑ i ∈ S, far u i) volume I.a I.b :=
    omi_regular_meas E Z hZ I.a I.b S Finset.univ (fun i j => j ≠ i)
      (fun r d : ℝ => d ≤ r) (measurableSet_Ici (a := dm N)) f hc
  have hImix : IntervalIntegrable mix volume I.a I.b :=
    omi_regular_meas E Z hZ I.a I.b I.J Finset.univ (fun _ j => j ∉ I.J)
      (fun r d : ℝ => r ≤ d) (measurableSet_Iic (a := dm N)) f hc
  have hIcross (k : ℝ → Fin N → Fin N → ℝ) (hk : ∀ i j, Continuous (fun u => k u i j))
      (S : Finset (Fin N)) :
      IntervalIntegrable (fun u => ∑ i ∈ S, cross k u i) volume I.a I.b := by
    have h := omi_regular_meas E Z hZ I.a I.b S Finset.univ (fun i j => j ∉ I.J ∧ j ∉ D.grp i)
      (fun r d : ℝ => r < d) (measurableSet_Iio (a := dm N)) k hk
    simpa only [cross, r, and_assoc] using h
  have hfar' := omi_regular_exceptional_rows Y hY' hA far
    (fun i _ => by simpa only [Finset.sum_singleton] using hIfar {i}) (fun i _ => hfar i)
  have hG' : (∫ u in I.a..I.b, ∑ i ∈ Y, cross f u i) ≤ G := hg
  have hW' : (∫ u in I.a..I.b, ∑ i ∈ Y, cross w u i) ≤ W := hw
  have hext : (∫ u in I.a..I.b, extF u) ≤ R*A+G+B := by
    have h := intervalIntegral.integral_mono_on hab hIext
      (((hIfar Y).add hImix).add (hIcross f hc Y)) (fun u _ => by
        have hle : (∑ i ∈ I.J, ∑ j ∈ Finset.univ.filter (fun j => j ∉ I.J ∧ r u i j < dm N),
            f u i j) ≤ mix u := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => hf₀ u i j)
          intro j hj
          obtain ⟨_, hjJ, hjr⟩ := Finset.mem_filter.mp hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjJ, hjr.le⟩
        have hpt := (hgroup u).2.2.2.1
        simp only [not_lt] at hpt
        exact hpt.trans (add_le_add (add_le_add le_rfl hle) le_rfl))
    rw [intervalIntegral.integral_add ((hIfar Y).add hImix) (hIcross f hc Y),
      intervalIntegral.integral_add (hIfar Y) hImix] at h
    have hmix' : (∫ u in I.a..I.b, mix u) ≤ B := hmix
    linarith only [h, hfar', hmix', hG']
  have hIntW : IntervalIntegrable intW volume I.a I.b :=
    (continuous_finsetSum _ fun B _ => continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => hcω i j).intervalIntegrable _ _
  have hNearW : IntervalIntegrable nearW volume I.a I.b :=
    omi_regular_meas E Z hZ I.a I.b X X (fun i j => i < j) (fun r d : ℝ => r < d)
      (measurableSet_Iio (a := dm N)) w hcω
  have h := intervalIntegral.integral_mono_on hab hNearW (hIntW.add (hIcross w hcω Y))
    (fun u _ => (hgroup u).2.2.2.2)
  rw [intervalIntegral.integral_add hIntW (hIcross w hcω Y)] at h
  have hFm (B : Finset (Fin N)) (hB : B ∈ F) : B.card ≤ m := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hB
    exact hm i hi
  exact h.trans (add_le_add (hsmall E hζ hβ N hN₀ hN Z hZ I.a I.b hab hb F hFm R
    (R*A+G+B) hF' hext) hW')

end ChaosF.Proofs
