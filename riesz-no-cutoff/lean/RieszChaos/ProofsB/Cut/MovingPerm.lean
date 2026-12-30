module

public import RieszChaos.ProofsB.Cut.CutMicroRows

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter

theorem cut_perm_sum {N : ℕ} (σ : Equiv.Perm (Fin N)) (i j : Fin N) (f : Fin N → Pos) :
    (∑ a ∈ predictionIndexSet i j, f (σ a)) =
      ∑ a ∈ predictionIndexSet (σ i) (σ j), f a :=
  Finset.sum_equiv σ (fun a => by simp) (fun _ _ => rfl)

theorem cut_perm_erase {N : ℕ} (σ : Equiv.Perm (Fin N)) (i j k : Fin N) (f : Fin N → Pos) :
    (∑ a ∈ (predictionIndexSet i j).erase k, f (σ a)) =
      ∑ a ∈ (predictionIndexSet (σ i) (σ j)).erase (σ k), f a :=
  Finset.sum_equiv σ (fun a => by simp) (fun _ _ => rfl)

set_option maxHeartbeats 450000 in
theorem cut_perm_background (D : CutTrial) (n N : ℕ) (s : ℝ) (σ : Equiv.Perm (Fin N))
    (i j : Fin N) (t : ℕ) (k : Fin N) (u : ℝ) (Z : Config N) :
    backgroundPath D.α D.χ D.row D.flow.Φ n s N i j t k u (Z ∘ σ) =
    backgroundPath D.α D.χ D.row D.flow.Φ n s N (σ i) (σ j) t (σ k) u Z := by
  induction t generalizing k u with
  | zero => rfl
  | succ t ih =>
    simp only [backgroundPath,σ.apply_eq_iff_eq,Function.comp_apply,ih]
    by_cases h : k = i ∨ k = j
    · simp [h]
    simp only [dite_eq_right h]
    congr 1
    funext r
    congr 1
    exact cut_perm_erase σ i j k (fun a =>
      predictionQ D.α D.χ D.row N (if t + 1 = n then signBPrime D.row N else signB D.row N)
        (position (backgroundPath D.α D.χ D.row D.flow.Φ n s N (σ i) (σ j) t (σ k) r Z -
          backgroundPath D.α D.χ D.row D.flow.Φ n s N (σ i) (σ j) t a r Z))
        (velocity (backgroundPath D.α D.χ D.row D.flow.Φ n s N (σ i) (σ j) t (σ k) r Z -
          backgroundPath D.α D.χ D.row D.flow.Φ n s N (σ i) (σ j) t a r Z)))

theorem cut_perm_tested (D : CutTrial) (n N : ℕ) (s : ℝ) (σ : Equiv.Perm (Fin N))
    (i j k : Fin N) (t : ℕ) (u : ℝ) (Z : Config N) :
    testedPath D.α D.χ D.row D.flow.Φ n s N i j k t u (Z ∘ σ) =
    testedPath D.α D.χ D.row D.flow.Φ n s N (σ i) (σ j) (σ k) t u Z := by
  induction t generalizing u with
  | zero => rfl
  | succ t ih =>
    simp only [testedPath,Function.comp_apply,ih,cut_perm_background D n N s σ]
    congr 1
    funext r
    congr 1
    exact cut_perm_sum σ i j (fun a =>
      predictionQ D.α D.χ D.row N (signB D.row N)
        (position (testedPath D.α D.χ D.row D.flow.Φ n s N (σ i) (σ j) (σ k) t r Z -
          backgroundPath D.α D.χ D.row D.flow.Φ n s N (σ i) (σ j) n a r Z))
        (velocity (testedPath D.α D.χ D.row D.flow.Φ n s N (σ i) (σ j) (σ k) t r Z -
          backgroundPath D.α D.χ D.row D.flow.Φ n s N (σ i) (σ j) n a r Z)))

end RieszChaos.ProofsB
