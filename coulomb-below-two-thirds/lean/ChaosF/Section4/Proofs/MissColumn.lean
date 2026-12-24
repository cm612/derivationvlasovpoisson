module
public import ChaosF.Section4.Proofs.MissSecant
public import ChaosF.Section4.Proofs.PackingRow
public import ChaosF.Section2.Proofs.ExtKernel

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
set_option backward.isDefEq.respectTransparency false

/-- Each omitted source has a bounded absolute near column and a
displacement-weighted far column; the retained target packing is used
separately on the two arrays. -/
theorem miss_column :
    ∃ C : ℝ, 0<C ∧ ∀ (χ ζ : ℝ → ℝ), RadialCutoff χ → Cutoff ζ → ∀ (N : ℕ), 1≤N → ∀ (X Y : Fin N → Pos) (S : Finset (Fin N))
      (x y : Pos) (ε d D M δ q : ℝ), 0<ε → ε≤d/16 → 0<d → d≤D → 1≤M → 0≤δ → 0≤q →
      (∀ i∈S, ‖X i-Y i‖ ≤ δ) →
      (∀ z, ((S.filter fun i => ‖X i-z‖≤D).card:ℝ) ≤ M) →
      (∀ z, ((S.filter fun i => ‖Y i-z‖≤D).card:ℝ) ≤ M) →
      ∑ i∈S,q*‖outForce χ ζ ε d (X i-x)-outForce χ ζ ε d (Y i-y)‖ ≤
        C*M*(q/d^2 + q*Real.log (2*N)/D^3*(δ+‖x-y‖)) := by
  classical
  obtain ⟨C₁,hC₁,hpack⟩ := packing_row_proof
  let C := max 64 (8*C₁)
  refine ⟨C,(by unfold C; positivity),?_⟩
  intro χ ζ hχ hζ N hN X Y S x y ε d D M δ q hε hεd hd hdD hM hδ hq herr hX hY
  have hD := hd.trans_le hdD
  have hXr := hpack N hN X S D M hD hM (fun z => by simpa [norm_sub_rev] using hX z) x
  have hYr := hpack N hN Y S D M hD hM (fun z => by simpa [norm_sub_rev] using hY z) y
  let K := outForce χ ζ ε d
  let A := S.filter fun i => ‖X i-x‖≤D ∨ ‖Y i-y‖≤D
  let B := S.filter fun i => ¬(‖X i-x‖≤D ∨ ‖Y i-y‖≤D)
  let w := fun i => q*‖K (X i-x)-K (Y i-y)‖
  have hAcard : (A.card:ℝ) ≤ 2*M := by
    have he : A=(S.filter fun i => ‖X i-x‖≤D) ∪ (S.filter fun i => ‖Y i-y‖≤D) := by ext i; simp [A]; tauto
    rw [he]
    have hh : (((S.filter fun i => ‖X i-x‖≤D)∪(S.filter fun i => ‖Y i-y‖≤D)).card:ℝ) ≤
      ((S.filter fun i => ‖X i-x‖≤D).card:ℝ)+((S.filter fun i => ‖Y i-y‖≤D).card:ℝ) := by exact_mod_cast Finset.card_union_le (S.filter fun i => ‖X i-x‖≤D) (S.filter fun i => ‖Y i-y‖≤D)
    linarith [hX x,hY y]
  have hnear (i : Fin N) : w i ≤ 32*q/d^2 := by
    have hnorm := norm_sub_le (K (X i-x)) (K (Y i-y))
    have h1 := (xt_out_le hχ hζ hε hd (X i-x)).2
    have h2 := (xt_out_le hχ hζ hε hd (Y i-y)).2
    unfold w K
    exact (mul_le_mul_of_nonneg_left (hnorm.trans (add_le_add h1 h2)) hq).trans_eq (by ring)
  have hfar (i : Fin N) (hi : i∈B) : w i ≤
      4*q*(δ+‖x-y‖)*((max D ‖X i-x‖^3)⁻¹+(max D ‖Y i-y‖^3)⁻¹) := by
    obtain ⟨hiS,hfar⟩ := mem_filter.mp hi
    have hx : D<‖X i-x‖ := lt_of_not_ge (fun he => hfar (Or.inl he))
    have hy : D<‖Y i-y‖ := lt_of_not_ge (fun he => hfar (Or.inr he))
    have he1 : K (X i-x) = (‖X i-x‖^3)⁻¹•(X i-x) :=
      xt_out_eq hχ hζ hε hεd hd ((by linarith : d/2≤D).trans hx.le)
    have he2 : K (Y i-y) = (‖Y i-y‖^3)⁻¹•(Y i-y) :=
      xt_out_eq hχ hζ hε hεd hd ((by linarith : d/2≤D).trans hy.le)
    have hdist : ‖(X i-x)-(Y i-y)‖ ≤ δ+‖x-y‖ := by
      rw [show (X i-x)-(Y i-y)=(X i-Y i)-(x-y) by abel]
      exact (norm_sub_le _ _).trans (add_le_add (herr i hiS) le_rfl)
    unfold w
    rw [he1,he2,max_eq_right hx.le,max_eq_right hy.le]
    refine (mul_le_mul_of_nonneg_left (miss_coulomb_secant _ _ (hD.trans hx) (hD.trans hy)) hq).trans ?_
    calc
      _ ≤ q*(4*((‖X i-x‖^3)⁻¹+(‖Y i-y‖^3)⁻¹)*(δ+‖x-y‖)) := by gcongr
      _ = _ := by ring
  have hsumA : ∑ i∈A,w i ≤ (2*M)*(32*q/d^2) := by
    calc
      _ ≤ ∑ _i∈A,32*q/d^2 := sum_le_sum fun i _ => hnear i
      _ = A.card*(32*q/d^2) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hAcard (by positivity)
  let W := fun i => (max D ‖X i-x‖^3)⁻¹+(max D ‖Y i-y‖^3)⁻¹
  have hW (i : Fin N) : 0 ≤ W i := by unfold W; positivity
  have hsumB : ∑ i∈B,w i ≤ (4*q*(δ+‖x-y‖))*(2*C₁*M*Real.log (2*N)/D^3) := by
    calc
      _ ≤ ∑ i∈B,4*q*(δ+‖x-y‖)*W i := sum_le_sum hfar
      _ = (4*q*(δ+‖x-y‖))*∑ i∈B,W i := by rw [mul_sum]
      _ ≤ (4*q*(δ+‖x-y‖))*∑ i∈S,W i :=
        mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => hW i)) (by positivity)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        unfold W
        simp only [sum_add_distrib,norm_sub_rev _ x,norm_sub_rev _ y]
        exact (add_le_add hXr hYr).trans_eq (by ring)
  change ∑ i∈S,w i ≤ _
  rw [←sum_filter_add_sum_filter_not S (fun i => ‖X i-x‖≤D ∨ ‖Y i-y‖≤D) w]
  have hlog : 0 ≤ Real.log (2*(N:ℝ)) := Real.log_nonneg (by exact_mod_cast (show 1≤2*N by omega))
  calc
    _ ≤ (2*M)*(32*q/d^2)+(4*q*(δ+‖x-y‖))*(2*C₁*M*Real.log (2*N)/D^3) := add_le_add hsumA hsumB
    _ = 64*(M*(q/d^2))+(8*C₁)*(M*(q*Real.log (2*N)/D^3*(δ+‖x-y‖))) := by ring
    _ ≤ C*(M*(q/d^2))+C*(M*(q*Real.log (2*N)/D^3*(δ+‖x-y‖))) :=
      add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    _ = _ := by ring
end ChaosF.Proofs
