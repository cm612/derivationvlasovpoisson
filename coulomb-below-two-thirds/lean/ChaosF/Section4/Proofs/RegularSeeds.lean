module
public import ChaosF.Section4.Proofs.RegularFastTube
public import ChaosF.Section4.Proofs.RegularGraphExceptions

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

noncomputable def regularFast {N : ℕ} (Z : Config N) : Finset (Fin N) :=
  univ.filter fun i=>logScale N^2<‖(Z i).2‖

noncomputable def regularTubeVisitors {N : ℕ} (h d : ℝ) (Z : Config N) (D : Finset (Fin N)) (i : Fin N) : Finset (Fin N) :=
  Dᶜ.filter fun j=>‖(Z j).2‖≤logScale N^2 ∧ ∃ u∈Icc 0 h,
    ‖((Z i).1+u • (Z i).2)-((Z j).1+u • (Z j).2)‖≤3*d

noncomputable def regularSeeds {N : ℕ} (h d : ℝ) (Z : Config N) (D : Finset (Fin N)) : Finset (Fin N) :=
  D∪(regularFast Z).biUnion (regularTubeVisitors h d Z D)

theorem regular_seed_count {N : ℕ} (h d : ℝ) (hN : 2≤N) (hh : 0<h) (hh1 : h≤1) (hd : 0<d)
    (Z : Config N) (D : Finset (Fin N)) (C Cs : ℝ) (m : ℕ) (hC : 0<C) (hCs : 0<Cs)
    (hBox : ∀ i,‖Z i‖≤(N:ℝ)^3)
    (hSpeed : ∑ i∈regularFast Z,(1+‖(Z i).2‖)≤Cs*likelihoodScale N)
    (hD : (D.card:ℝ)≤C*logScale N^m*likelihoodScale N)
    (hsc : (N:ℝ)*h*d^2≤1)
    (hTube : ∀ x v : Pos, ‖x‖ ≤ 2 * N ^ 3 → ‖v‖ ≤ 2 * N ^ 3 → ∀ u₀ ∈ Icc (-1 : ℝ) 1, ∀ l ∈ Set.Icc (0:ℝ) (10 * h * logScale N ^ 2 / (logScale N ^ 2 + ‖v‖)),
      ((Dᶜ.filter fun j => ‖(Z j).2‖ ≤ logScale N ^ 2 ∧ ∃ u ∈ Icc u₀ (u₀ + l), ‖(x + (u - u₀) • v) - ((Z j).1 + u • (Z j).2)‖ ≤ 20 * d).card : ℝ) ≤ C * logScale N ^ m * (1 + N * h * d ^ 2)) :
    ((regularFast Z).card:ℝ)≤Cs*likelihoodScale N ∧
    ((regularSeeds h d Z D).card:ℝ)≤C*(1+4*Cs)*logScale N^m*likelihoodScale N := by
  classical
  have hL : 1≤logScale N := by obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hL,_⟩ := coarse_scale_bounds N hN; exact hL
  have hL0 : 0≤logScale N := by linarith
  have hF : ((regularFast Z).card:ℝ)≤Cs*likelihoodScale N := by
    calc
      _ = ∑ _i∈regularFast Z,(1:ℝ) := by simp
      _ ≤ ∑ i∈regularFast Z,(1+‖(Z i).2‖) := sum_le_sum fun i _=>by linarith [norm_nonneg (Z i).2]
      _ ≤ _ := hSpeed
  refine ⟨hF,?_⟩
  have hV (i : Fin N) : ((regularTubeVisitors h d Z D i).card:ℝ)≤
      (4*C*logScale N^m)*(1+‖(Z i).2‖) := by
    have htube := regular_fast_tube h d hN hh hh1 hd Z D C m hC.le hBox hTube i
    calc
      _ ≤ 2*(1+‖(Z i).2‖)*C*logScale N^m*(1+(N:ℝ)*h*d^2) := htube
      _ ≤ 2*(1+‖(Z i).2‖)*C*logScale N^m*2 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  have hVsum : (((regularFast Z).biUnion (regularTubeVisitors h d Z D)).card:ℝ)≤
      (4*C*logScale N^m)*(Cs*likelihoodScale N) := by
    calc
      _ ≤ ∑ i∈regularFast Z,((regularTubeVisitors h d Z D i).card:ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ i∈regularFast Z,(4*C*logScale N^m)*(1+‖(Z i).2‖) := sum_le_sum fun i _=>hV i
      _ ≤ _ := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left hSpeed (by positivity)
  unfold regularSeeds
  have hcard : ((D∪(regularFast Z).biUnion (regularTubeVisitors h d Z D)).card:ℝ)≤(D.card:ℝ)+(((regularFast Z).biUnion (regularTubeVisitors h d Z D)).card:ℝ) := by
    exact_mod_cast Finset.card_union_le _ _
  exact hcard.trans ((add_le_add hD hVsum).trans_eq (by ring))

end ChaosF.Proofs
