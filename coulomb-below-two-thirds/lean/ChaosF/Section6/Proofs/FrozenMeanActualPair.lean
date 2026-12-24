module
public import ChaosF.Section6.Proofs.FrozenMeanPairJets
public import ChaosF.Section6.Proofs.FrozenMeanConcreteJets

@[expose] public section
namespace ChaosF.S6
open Set Metric ChaosF.Proofs

/-- The individual force terms of the actual frozen position model,
with the fixed other source at (Y), have the same coarse row weight
for the true and affine-replacement paths. -/
theorem frozen_actual_pair_jets {F : Pred} {N : ℕ} (s : ℝ)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2) (hR : 0<scRf N)
    (z : Phase) (u : ℝ) (hu : u∈Icc s F.θ)
    (Y Y₀ : Pos) (hY : ‖Y-Y₀‖≤2*scRf N) (H : ℝ) (hH : 0≤H)
    (hc : ContDiff ℝ 2 (frozenLeftPath F (N:=N) s z u))
    (hjet : ∀ x, ‖iteratedFDeriv ℝ 2 (frozenLeftPath F (N:=N) s z u) x‖≤H*scRf N^2)
    (x : Pos) (hx : x∈ball (0:Pos) 3) :
    let r := scRf N
    let X := frozenLeftPath F (N:=N) s z
    let K := F.KR
    let W := ((r+‖X u 0-Y₀‖)^3)⁻¹
    let f := fun x => K (X u x-Y)
    let g := fun x => K (frozenTangent X u x-Y)
    let C₁ := max 0 (Bs 1)*10^3
    let C₂ := max 0 (Bs 2)*10^4
    ‖f x-g x‖ ≤ (9*H*C₁)*r^2*W ∧
    ‖fderiv ℝ f x-fderiv ℝ g x‖ ≤ (9*H*(C₂*2+C₁))*r^2*W ∧
    (∀ j, 1≤j → ‖iteratedFDeriv ℝ j g x‖ ≤
      max 0 (Bs j)*2^j*10^3*r*W) ∧
    ‖fderiv ℝ f x‖ ≤ (C₁*2)*r*W := by
  dsimp only
  let r := scRf N
  let X := frozenLeftPath F (N:=N) s z
  let a := fun x => X u x-Y
  let b := fun x => frozenTangent X u x-Y
  let c := X u 0-Y₀
  let L := fderiv ℝ (X u) 0
  have hu' : u∈Icc F.α F.θ := ⟨h.mem.1.trans hu.1,hu.2⟩
  obtain ⟨hLip,hL⟩ := frozen_left_path_lip s P Bs T pad Cf cf h hexp hR z u hu'
  have hX (x : Pos) : DifferentiableAt ℝ (X u) x := hc.differentiable (by norm_num) x
  have hd (x : Pos) : fderiv ℝ a x = fderiv ℝ (X u) x := ((hX x).hasFDerivAt.sub_const Y).fderiv
  have hdiffb (x : Pos) : HasFDerivAt b L x :=
    ((L.hasFDerivAt.const_add (X u 0)).sub_const Y)
  have he := frozen_tangent_errors X u r H hH hc.contDiffOn (fun x _ => hjet x) x hx
  have hLb : ‖L‖≤2*r := hL 0
  have hx' : ‖x‖<3 := by simpa [dist_zero_right] using (mem_ball.mp hx)
  have ha : ‖a x-c‖ ≤ 8*r := by
    have he' : a x-c=(X u x-X u 0)-(Y-Y₀) := by unfold a c; abel
    rw [he']
    have hD : ‖X u x-X u 0‖≤(2*r)*3 := by
      have h := (hLip x 0)
      change ‖X u x-X u 0‖≤2*r*‖x-0‖ at h
      rw [sub_zero] at h
      exact h.trans (mul_le_mul_of_nonneg_left hx'.le (by positivity))
    exact (norm_sub_le _ _).trans ((add_le_add hD hY).trans_eq (by change 2*r*3+2*r=8*r; ring))
  have hb : ‖b x-c‖ ≤ 8*r := by
    have he' : b x-c=L x-(Y-Y₀) := by unfold b c frozenTangent L; abel
    rw [he']
    have hD := (L.le_opNorm x).trans (mul_le_mul hLb hx'.le (norm_nonneg _) (by positivity))
    exact (norm_sub_le _ _).trans ((add_le_add hD hY).trans_eq (by change 2*r*3+2*r=8*r; ring))
  have ha' : a x∈ball c (9*r) := mem_ball.mpr (by rw [dist_eq_norm]; linarith)
  have hb' : b x∈ball c (9*r) := mem_ball.mpr (by rw [dist_eq_norm]; linarith)
  have hab : ‖a x-b x‖≤(9*H)*r^2 := by
    change ‖X u x-Y-(frozenTangent X u x-Y)‖≤_
    rw [sub_sub_sub_cancel_right]
    exact he.1
  have hab' : ‖fderiv ℝ a x-fderiv ℝ b x‖≤(9*H)*r^2 := by
    rw [hd,(hdiffb x).fderiv]
    have hh := he.2
    rw [frozen_tangent_fderiv] at hh
    exact hh.trans (by nlinarith [mul_nonneg hH (sq_nonneg r)])
  have hda : DifferentiableAt ℝ a x := ((hX x).hasFDerivAt.sub_const Y).differentiableAt
  have haB : ‖fderiv ℝ a x‖≤2*r := by rw [hd]; exact hL x
  have hp := frozen_trunc_pair_error h.ok.trunc hR 9 2 (9*H) (by norm_num) (by norm_num)
    (by positivity) c a b x hda (hdiffb x).differentiableAt ha' hb' hab hab' haB
  have h9 : (1:ℝ)+9=10 := by norm_num
  refine ⟨?_,?_,?_,?_⟩
  · simpa [a,b,c,r,X,h9] using hp.1
  · simpa [Function.comp_def,a,b,c,r,X,h9] using hp.2
  · intro j hj
    have hB : ‖(L x+(X u 0-Y))-c‖≤9*r := by
      have he' : L x+(X u 0-Y)=b x := by unfold b frozenTangent L; abel
      rw [he']
      exact hb.trans (by linarith)
    have h := frozen_affine_trunc_jet h.ok.trunc hR 9 2 (by norm_num) (by norm_num)
      L hLb (X u 0-Y) c x hB j hj
    have he' : (fun x => F.KR (L x+(X u 0-Y))) = F.KR ∘ b := by
      funext y
      change F.KR (L y+(X u 0-Y)) = F.KR (b y)
      congr 1
      unfold b L frozenTangent
      abel
    rw [he'] at h
    simpa [Function.comp_def,b,c,X,r,h9] using h
  · change ‖fderiv ℝ (F.KR ∘ a) x‖≤_
    rw [fderiv_comp x (h.ok.trunc.smooth.differentiable (by simp) _) hda]
    have h := (frozen_trunc_derivative_ball h.ok.trunc hR 9 (by norm_num) c (a x) ha').1
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul h haB (norm_nonneg _) (by positivity)).trans_eq (by ring))

end ChaosF.S6
