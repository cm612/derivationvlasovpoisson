module

public import ChaosF.Section7.Proofs.SignedIncrAffineMult
public import ChaosF.Section7.Proofs.SignedIncrAffineRowJets
public import ChaosF.Section7.Proofs.SignedIncrMultiplierJets
public import ChaosF.Section7.Proofs.SignedIncrTwoJetProduct

@[expose] public section
namespace ChaosF.S7
open Set Metric MeasureTheory S6 ChaosF.Proofs
open scoped ContDiff

private theorem signed_incr_sum_sq_le {I : Type*} (S : Finset I) (B : I → ℝ)
    (hB : ∀ k ∈ S, 0 ≤ B k) : (∑ k ∈ S,(B k)^2) ≤ (∑ k ∈ S,B k)^2 := by
  classical
  rw [pow_two,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k hk
  rw [pow_two]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum hB hk) (hB k hk)

set_option maxHeartbeats 600000 in
/-- Two derivatives of the smooth affine multiplier cost at most
a fixed multiple of (1+Λ^2). The positive actual gate is used only
to bound the two coarse row sums. -/
theorem signed_incr_affine_mult_jets (P : Prof) (hP : P.Ok) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : Pred} {N : ℕ} (s : ℝ) (Zh : Config N)
      (ξ ζ : Fin N → Pos) (hξ : ∀ k, ‖ξ k‖ ≤ 1) (hζ : ∀ k, ‖ζ k‖ ≤ 1)
      (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
      (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
      (hR : 0<scRf N) (hτ : 0<scTau N) (hf : 4*scRf N ≤ 2*scYf N)
      (hy : 4*scRf N ≤ 2*scYv N) (hu : 4*scRf N ≤ 2*scUv N)
      (A Λ : ℝ) (hΛ : 0 ≤ Λ) (S : Finset (Fin N)) (hS : F.Coarse s Zh A Λ S)
      (e i j : Fin N) (hi : i ∈ S) (hj : j ∈ S) (hgate : 0<F.mult s (shift Zh ζ) i j),
      let G := fun x => signedIncrAffineMult (F:=F) s Zh (Function.update ξ e x) i j
      ContDiffOn ℝ 2 G (ball (0:Pos) 3) ∧
      (∀ x, G x ∈ Icc (0:ℝ) 1) ∧
      ∀ x ∈ ball (0:Pos) 3, ∀ n ≤ (2:ℕ), ‖iteratedFDeriv ℝ n G x‖ ≤ C*(1+Λ^2) := by
  obtain ⟨K,hK,hJ⟩ := signed_incr_affine_lrow_jets P hP
  obtain ⟨D,hD,hMult⟩ := signed_incr_multiplier_jets P.χ hP.χ
  let A := 125000*K
  let B₁ := D*A
  let B₂ := (D*A)^2+D*A^2+D*A
  let C := 1+2*B₁+2*B₂+2*B₁^2
  have hA : 0 ≤ A := by unfold A; positivity
  have hB₁ : 0 ≤ B₁ := by unfold B₁; positivity
  have hB₂ : 0 ≤ B₂ := by unfold B₂; positivity
  refine ⟨C,by unfold C; positivity,?_⟩
  intro F N s Zh ξ ζ hξ hζ Bs T pad Cf cf h hexp hR hτ hf hy hu A₀ Λ hΛ S hS e i j hi hj hgate
  let I := (Finset.univ.erase i).erase j
  let U := ball (0:Pos) 3
  let g := gz 2 N
  let l (a k : Fin N) (x : Pos) := signedIncrAffineLrow (F:=F) s Zh (Function.update ξ e x) a k
  let f (a : Fin N) := fun x => ∏ k ∈ I,P.χ (g*l a k x)
  let R (a k : Fin N) := K*F.Bw s Zh (Icc F.α F.θ) a k
  have hpF : F.P.Ok := h.prof.symm ▸ hP
  have hχ : F.P.χ=P.χ := congrArg Prof.χ h.prof
  have h_g : 0<g := by
    exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by have := h.two; omega)) _
  have hR₀ (a k : Fin N) : 0 ≤ R a k := by unfold R Pred.Bw charge scTau powScale; positivity
  have hl (a k : Fin N) := hJ s Zh ξ hξ Bs T pad Cf cf h hR (by linarith) (by linarith) e a k
  have hgate' : 0<F.mult s (shift Zh ζ) j i := by rwa [cap_mult_symm]
  have hRow (a k : Fin N) : F.Bw s Zh (Icc F.α F.θ) a k ≤ F.Bw s Zh (Icc F.α F.θ) a k := le_rfl
  have hs (a b : Fin N) (ha : a ∈ S) (hm : 0<F.mult s (shift Zh ζ) a b) :
      ∑ k ∈ (Finset.univ.erase a).erase b,R a k ≤ A*Λ/g := by
    unfold R
    rw [←Finset.mul_sum]
    exact ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun k _ => hRow a k)) hK).trans
      (mul_le_mul_of_nonneg_left (signed_incr_coarse_row_sum s Zh ζ P Bs T pad Cf cf A₀ Λ h hpF S hS a b ha
        hexp hζ hR hτ hf hy hu hm) hK)).trans_eq (by unfold A g; ring)
  have hi' : (∑ k ∈ I,R i k) ≤ A*Λ/g := hs i j hi hgate
  have hj' : (∑ k ∈ I,R j k) ≤ A*Λ/g := by
    have he : (Finset.univ.erase j).erase i=I := by
      ext k
      simp only [I,Finset.mem_erase,Finset.mem_univ,and_true]
      exact and_comm
    rw [←he]
    exact hs j i hj hgate'
  have hcut (a : Fin N) (x : Pos) : f a x ∈ Icc (0:ℝ) 1 :=
    ⟨Finset.prod_nonneg (fun _ _ => (hP.χ.range _).1),
      Finset.prod_le_one₀ (fun _ _ => (hP.χ.range _).1) (fun _ _ => (hP.χ.range _).2)⟩
  have hJets (a : Fin N) (hsa : (∑ k ∈ I,R a k) ≤ A*Λ/g) :
      ContDiffOn ℝ 2 (f a) U ∧ ∀ x ∈ U,
        ‖iteratedFDeriv ℝ 1 (f a) x‖ ≤ B₁*Λ ∧
        ‖iteratedFDeriv ℝ 2 (f a) x‖ ≤ B₂*(1+Λ^2) := by
    have hh (x : Pos) (hx : x ∈ U) := hMult I (l a) U isOpen_ball x hx g h_g.le (R a) (R a)
      (fun k _ => (hl a k).1) (fun k _ => (hl a k).2 x hx 1 (by norm_num) (by norm_num))
      (fun k _ => (hl a k).2 x hx 2 (by norm_num) (by norm_num))
    refine ⟨(hh 0 (mem_ball_self (by norm_num))).1,?_⟩
    intro x hx
    obtain ⟨_,_,_,h₁,h₂⟩ := hh x hx
    let W := ∑ k ∈ I,R a k
    have hW : 0 ≤ W := Finset.sum_nonneg (fun k _ => hR₀ a k)
    have hgw : g*W ≤ A*Λ := (le_div_iff₀' h_g).mp hsa
    have hsq := pow_le_pow_left₀ (mul_nonneg h_g.le hW) hgw 2
    have hsum := signed_incr_sum_sq_le I (R a) (fun k _ => hR₀ a k)
    have h₁' : D*g*W ≤ B₁*Λ := by
      simpa only [B₁,mul_assoc] using mul_le_mul_of_nonneg_left hgw hD
    refine ⟨h₁.trans h₁',h₂.trans ?_⟩
    change (D*g*W)^2+D*(g^2*(∑ k ∈ I,(R a k)^2)+g*W) ≤ _
    calc
      _ ≤ (B₁*Λ)^2+D*(g^2*W^2+A*Λ) :=
        add_le_add (pow_le_pow_left₀ (by positivity) h₁' 2)
          (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hsum (by positivity)) hgw) hD)
      _ ≤ (B₁*Λ)^2+D*((A*Λ)^2+A*Λ) := by
        rw [←mul_pow]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hsq le_rfl) hD)
      _ ≤ _ := by
        have hΛ' : Λ ≤ 1+Λ^2 := by nlinarith [sq_nonneg (Λ-1)]
        have hΛ₂ : Λ^2 ≤ 1+Λ^2 := by linarith
        have h₁ := mul_le_mul_of_nonneg_left hΛ₂ (sq_nonneg B₁)
        have h₂ := mul_le_mul_of_nonneg_left hΛ₂ (mul_nonneg hD (sq_nonneg A))
        have h₃ := mul_le_mul_of_nonneg_left hΛ' (mul_nonneg hD hA)
        unfold B₂ B₁
        nlinarith
  obtain ⟨hfi,hji⟩ := hJets i hi'
  obtain ⟨hfj,hjj⟩ := hJets j hj'
  have he : (fun x => signedIncrAffineMult (F:=F) s Zh (Function.update ξ e x) i j) =
      fun x => f i x*f j x := by
    funext x
    simp only [signedIncrAffineMult,hχ,f,l,I,g,Finset.prod_mul_distrib]
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [he]
    exact hfi.mul hfj
  · intro x
    rw [congrFun he x]
    exact ⟨mul_nonneg (hcut i x).1 (hcut j x).1,
      mul_le_one₀ (hcut i x).2 (hcut j x).1 (hcut j x).2⟩
  intro x hx n hn
  rw [he]
  have hM : 0 ≤ 1+Λ^2 := by positivity
  have hi₀ : ‖f i x‖ ≤ 1 := by rw [Real.norm_of_nonneg (hcut i x).1]; exact (hcut i x).2
  have hj₀ : ‖f j x‖ ≤ 1 := by rw [Real.norm_of_nonneg (hcut j x).1]; exact (hcut j x).2
  have hW : C*(1+Λ^2) ≥ 1 := by unfold C; nlinarith
  have hC₁ := (hji x hx).1
  have hC₂ := (hji x hx).2
  have hD₁ := (hjj x hx).1
  have hD₂ := (hjj x hx).2
  -- Apply the local product calculus on the open offset ball.
  have hloc (k : ℕ) (hk : k ≤ 2) :=
    norm_iteratedFDerivWithin_mul_le hfi hfj isOpen_ball.uniqueDiffOn hx (by exact_mod_cast hk : (k:ℕ∞ω) ≤ 2)
  interval_cases n
  · rw [norm_iteratedFDeriv_zero,norm_mul]
    exact (mul_le_one₀ hi₀ (norm_nonneg _) hj₀).trans hW
  · have hh := hloc 1 (by norm_num)
    simp only [iteratedFDerivWithin_of_isOpen _ (show IsOpen U from isOpen_ball) hx] at hh
    refine hh.trans ?_
    norm_num [Finset.sum_range_succ, show (1-0:ℕ)=1 by decide,show (1-1:ℕ)=0 by decide,
      norm_iteratedFDeriv_zero,norm_iteratedFDeriv_one] at *
    simp only [Nat.sub_zero,Nat.sub_self,norm_iteratedFDeriv_zero,norm_iteratedFDeriv_one,Real.norm_eq_abs]
    rw [show (1 - 1 : ℕ) = 0 by decide,norm_iteratedFDeriv_zero,Real.norm_eq_abs]
    have hsum := add_le_add (mul_le_mul hi₀ hD₁ (norm_nonneg _) zero_le_one)
      (mul_le_mul hC₁ hj₀ (abs_nonneg _) (by positivity))
    refine hsum.trans ?_
    have hh : Λ ≤ 1+Λ^2 := by nlinarith [sq_nonneg (Λ-1)]
    unfold C
    nlinarith [mul_le_mul_of_nonneg_left hh hB₁,mul_nonneg hB₂ hM,mul_nonneg (sq_nonneg B₁) hM]
  · have hh := hloc 2 (by norm_num)
    simp only [iteratedFDerivWithin_of_isOpen _ (show IsOpen U from isOpen_ball) hx] at hh
    refine hh.trans ?_
    norm_num [Finset.sum_range_succ, show (2-0:ℕ)=2 by decide,show (2-1:ℕ)=1 by decide,
      show (2-2:ℕ)=0 by decide,norm_iteratedFDeriv_zero,norm_iteratedFDeriv_one] at *
    have hb : 0 ≤ B₁*Λ := mul_nonneg hB₁ hΛ
    have hmid := mul_le_mul hC₁ hD₁ (norm_nonneg _) hb
    have hsum := add_le_add (add_le_add
        (mul_le_mul hi₀ hD₂ (norm_nonneg _) zero_le_one)
        (mul_le_mul_of_nonneg_left hmid (by norm_num : (0:ℝ) ≤ 2)))
      (mul_le_mul hC₂ hj₀ (abs_nonneg _) (by positivity))
    simp only [Nat.sub_zero,Nat.sub_self,norm_iteratedFDeriv_zero,norm_iteratedFDeriv_one,Real.norm_eq_abs]
    rw [show (2 - 1 : ℕ) = 1 by decide, norm_iteratedFDeriv_one,
      show (2 - 2 : ℕ) = 0 by decide,norm_iteratedFDeriv_zero,Real.norm_eq_abs]
    calc
      _ ≤ (1*(B₂*(1+Λ^2))+2*((B₁*Λ)*(B₁*Λ)))+(B₂*(1+Λ^2))*1 := by
        convert hsum using 1 <;> ring
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left (show Λ^2 ≤ 1+Λ^2 by linarith) (sq_nonneg B₁)
        unfold C
        nlinarith [mul_nonneg hB₁ hM]

end ChaosF.S7
