module
public import ChaosF.Section5.Proofs.MidBSliding
public import ChaosF.Gen.EnvVel
public import ChaosF.Gen.KernelPiece

@[expose] public section
namespace ChaosF.Proofs
open S5 Set Finset Classical MeasureTheory

noncomputable def midBTime {N : ℕ} (I : Step N) (j : Fin (N^10+1)) : ℝ :=
  min I.b (I.a+(j.val:ℝ)/(N:ℝ)^10)

theorem mid_B_grid_mem {N : ℕ} (I : Step N) (hN : 2≤N) (ht : I.a≤I.b) (j : Fin (N^10+1)) :
    midBTime I j∈Icc I.a I.b := ⟨le_min ht (le_add_of_nonneg_right (by positivity)),min_le_left _ _⟩

theorem mid_B_grid_cover {N : ℕ} (I : Step N) (hN : 2≤N) (hI : I.Inner) {T : ℝ} (ht : I.InTime T)
    (u : ℝ) (hu : u∈Icc I.a I.b) :
    ∃ j : Fin (N^10+1),midBTime I j≤u ∧ u-midBTime I j≤1/(N:ℝ)^10 := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hM : 0<(N:ℝ)^10 := by positivity
  have hh := (future_step_scales N hN).2.2.2.2.2.2.2.1
  have hdist : u-I.a≤1 := by linarith [hu.2,ht.length,hI.1]
  let x := (u-I.a)*(N:ℝ)^10
  have hx : 0≤x := mul_nonneg (sub_nonneg.mpr hu.1) hM.le
  have hx' : x≤(N:ℝ)^10 := by unfold x; exact mul_le_of_le_one_left hM.le hdist
  let k := ⌊x⌋₊
  have hk₁ : (k:ℝ)≤x := Nat.floor_le hx
  have hk₂ : x<(k:ℝ)+1 := Nat.lt_floor_add_one _
  have hk : k≤N^10 := by exact_mod_cast hk₁.trans hx'
  let j : Fin (N^10+1) := ⟨k,by omega⟩
  have hju : I.a+(j.val:ℝ)/(N:ℝ)^10≤u := by
    have h := (div_le_iff₀ hM).mpr hk₁
    change (j.val:ℝ)/(N:ℝ)^10≤u-I.a at h
    linarith
  have he : midBTime I j=I.a+(j.val:ℝ)/(N:ℝ)^10 := min_eq_right (hju.trans hu.2)
  refine ⟨j,he ▸ hju,?_⟩
  rw [he]
  apply (le_div_iff₀ hM).2
  have h : (j.val:ℝ)/(N:ℝ)^10*(N:ℝ)^10=j.val := div_mul_cancel₀ _ hM.ne'
  unfold x at hk₂
  nlinarith only [hk₂,h]

set_option maxHeartbeats 450000 in
theorem mid_B_grid_integral {N : ℕ} (hN : 2≤N) {E : Env} {pad Cf cf : ℝ}
    (hE : E.Good pad Cf cf) (I : Step N) (hI : I.Inner) (ht : I.InTime E.T)
    (τ : ℝ) (hτ : 0<τ) (hτp : τ≤pad/2) (K : Pos→Pos) (hKc : Continuous K)
    (hKodd : ∀ x,K (-x)= -K x) (M : ℝ) (hM : 0≤M) (hKb : ∀ x,‖K x‖≤M)
    (Z : ℝ→Config N) (S : Finset (Fin N)) (δ : ℝ) (hδ : 0≤δ)
    (hgrid : ∀ j : Fin (N^10+1),
      |pairSum S (primitiveBS E.s E.f E.φ K N τ (midBTime I j)) (I.ref E Z false (midBTime I j))|≤δ) :
    |∫ u in I.a..I.b,pairSum S (primitiveBS E.s E.f E.φ K N τ u) (I.ref E Z false u)|≤
      (δ+(N:ℝ)^2*(charge N/τ*(16*Cf*M)/(N:ℝ)^10))*scH N := by
  let B := fun t=>pairSum S (primitiveBS E.s E.f E.φ K N τ t) (I.ref E Z false t)
  let L := charge N/τ*(16*Cf*M)
  have hL : 0≤L := by unfold L charge; positivity [hE.data.C_pos]
  have hh : 0<scH N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) _
  have hpoint (u : ℝ) (hu : u∈Icc I.a I.b) : |B u|≤δ+(N:ℝ)^2*(L/(N:ℝ)^10) := by
    obtain ⟨j,hju,hgap⟩ := mid_B_grid_cover I hN hI ht u hu
    let s := midBTime I j
    have hs : s∈Icc I.a I.b := mid_B_grid_mem I hN ht.order j
    let F : Fin 1→Phase→Phase→ℝ := fun _ x y=>primitiveBS E.s E.f E.φ K N τ s (E.φ s I.a x) (E.φ s I.a y)
    let P := fun x y=>primitiveBS E.s E.f E.φ K N τ u (E.φ u I.a x) (E.φ u I.a y)
    have hPair (x y : Phase) : |P x y-∑ l,F l x y|≤L/(N:ℝ)^10 := by
      simp only [F,Fintype.sum_unique,P]
      exact (mid_B_sliding_pair hE I ht τ hτ hτp K hKc hKodd M hM hKb x y s u hs hu hju).trans
        ((mul_le_mul_of_nonneg_left hgap hL).trans_eq (by ring))
    have h := mid_pairSum_approx S P F (Z I.a) (L/(N:ℝ)^10) (by positivity) hPair
    simp only [Fintype.sum_unique] at h
    have he : |B u-B s|≤(N:ℝ)^2*(L/(N:ℝ)^10) := h
    have he' : B u=(B u-B s)+B s := by ring
    rw [he']
    exact (abs_add_le _ _).trans ((add_le_add he (hgrid j)).trans_eq (by ring))
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=I.a) (b:=I.b)
    (f:=B) (C:=δ+(N:ℝ)^2*(L/(N:ℝ)^10)) (fun u hu=>by
      rw [uIoc_of_le ht.order] at hu
      exact hpoint u ⟨hu.1.le,hu.2⟩)
  have h' : |∫ u in I.a..I.b,B u|≤(δ+(N:ℝ)^2*(L/(N:ℝ)^10))*(I.b-I.a) := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.order)] using h
  exact h'.trans (mul_le_mul_of_nonneg_left (hI.1 ▸ ht.length) (by positivity))

end ChaosF.Proofs
