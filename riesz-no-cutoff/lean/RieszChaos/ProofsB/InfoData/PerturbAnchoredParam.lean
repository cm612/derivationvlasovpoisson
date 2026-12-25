module
public import RieszChaos.ProofsB.InfoData.PerturbBumpCovector
public import RieszChaos.ProofsB.InfoData.PerturbTopJet
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section
namespace RieszChaos.ProofsB
open Set Finset
open scoped ContDiff

/-- The parameter-derivative composition at a fixed base parameter.
Anchor the active linear parameter term at that parameter; every
differentiation of its affine increment either vanishes or costs just
one derivative. This avoids paying an extra factor m^9 in the
log-density bound. -/
theorem w1_anchored_param_comp {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set V} {ψ : V→E} {b : E→ℝ} {Q : E→V→L[ℝ] ℝ}
    {n : ℕ} {x : V} (hx : x∈s) (hu : UniqueDiffOn ℝ s)
    (hψ : ContDiffOn ℝ n ψ s) (hb : ContDiff ℝ n b) (hQ : ContDiff ℝ n Q)
    {D A : ℝ} (hD : 1≤D) (hA : 0≤A)
    (hψb : ∀ j : ℕ,1≤j→j≤n→‖iteratedFDerivWithin ℝ j ψ s x‖≤D^j)
    (hgb : ∀ j : ℕ,1≤j→j≤n→‖iteratedFDeriv ℝ j (fun y=>b y+Q y x) (ψ x)‖≤A)
    (hQb : ∀ j≤n,‖iteratedFDeriv ℝ j Q (ψ x)‖≤D) :
    ∀ j : ℕ,1≤j→j≤n→
      ‖iteratedFDerivWithin ℝ j (fun ξ=>b (ψ ξ)+Q (ψ ξ) ξ) s x‖≤
        ((n.factorial:ℝ)*(A+(n+1:ℕ)*2^n))*D^j := by
  intro j hj hjn
  let g := fun y=>b y+Q y x
  let G := fun y=>g y-g (ψ x)
  let P := fun ξ=>Q (ψ ξ)
  let q := fun ξ : V=>ξ-x
  have hg : ContDiff ℝ n g := hb.add (hQ.clm_apply contDiff_const)
  have hG : ContDiff ℝ n G := hg.sub contDiff_const
  have hP : ContDiffOn ℝ n P s := hQ.comp_contDiffOn hψ
  have hq : ContDiff ℝ n q := contDiff_id.sub contDiff_const
  have hfact (i : ℕ) (hi : i≤n) : (i.factorial:ℝ)≤n.factorial := by exact_mod_cast Nat.factorial_le hi
  have hC (i : ℕ) (hi : i≤j) : ‖iteratedFDerivWithin ℝ i G univ (ψ x)‖≤A := by
    rcases Nat.eq_zero_or_pos i with rfl|hi0
    · simpa [G,norm_iteratedFDerivWithin_zero] using hA
    · unfold G
      rw [iteratedFDerivWithin_sub_const_apply hi0 uniqueDiffOn_univ (Set.mem_univ _),iteratedFDerivWithin_univ]
      exact hgb i hi0 (hi.trans hjn)
  have hgcomp := norm_iteratedFDerivWithin_comp_le hG.contDiffOn hψ (by exact_mod_cast hjn)
    uniqueDiffOn_univ hu (mapsTo_univ _ _) hx hC (fun i hi1 hi=>hψb i hi1 (hi.trans hjn))
  have heG : g ∘ ψ = fun ξ=>(G ∘ ψ) ξ+g (ψ x) := by
    funext ξ; simp [G]
  have hgb' : ‖iteratedFDerivWithin ℝ j (g ∘ ψ) s x‖≤(n.factorial:ℝ)*A*D^j := by
    rw [heG,iteratedFDerivWithin_add_const_apply hj hu hx]
    exact hgcomp.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hfact j hjn) hA) (by positivity))
  have hPb (i : ℕ) (hi : i≤j) :
      ‖iteratedFDerivWithin ℝ i P s x‖≤(n.factorial:ℝ)*D*D^i := by
    have hc := norm_iteratedFDerivWithin_comp_le hQ.contDiffOn hψ (n:=i) (by exact_mod_cast hi.trans hjn)
      uniqueDiffOn_univ hu (mapsTo_univ _ _) hx
      (C:=D) (D:=D) (fun k hk=>by rw [iteratedFDerivWithin_univ]; exact hQb k (hk.trans (hi.trans hjn)))
      (fun k hk1 hk=>hψb k hk1 (hk.trans (hi.trans hjn)))
    exact hc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hfact i (hi.trans hjn)) (by linarith)) (by positivity))
  have hq0 : iteratedFDerivWithin ℝ 0 q s x=0 := by ext m; simp [q,iteratedFDerivWithin_zero_apply]
  have hq1 : ‖iteratedFDerivWithin ℝ 1 q s x‖≤1 := by
    rw [norm_iteratedFDerivWithin_one q (hu x hx)]
    have hq' := (hasFDerivAt_id (𝕜:=ℝ) x).sub_const x
    rw [show fderivWithin ℝ q s x=_ from hq'.hasFDerivWithinAt.fderivWithin (hu x hx)]
    exact ContinuousLinearMap.norm_id_le
  have hqz (k : ℕ) (hk : 2≤k) (hkn : k≤n) :
      iteratedFDerivWithin ℝ k q s x=0 := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hu (hq.of_le (by exact_mod_cast hkn)).contDiffAt hx]
    obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
    have hqd : fderiv ℝ q=fun _=>ContinuousLinearMap.id ℝ V :=
      funext fun y=>((hasFDerivAt_id (𝕜:=ℝ) y).sub_const x).fderiv
    rw [ha,iteratedFDeriv_succ_eq_comp_right,hqd]
    simp [iteratedFDeriv_const_of_ne (by omega : a≠0)]
  have hterm : ‖iteratedFDerivWithin ℝ j (fun ξ=>P ξ (q ξ)) s x‖≤
      (n.factorial:ℝ)*((n+1:ℕ)*2^n)*D^j := by
    refine (norm_iteratedFDerivWithin_clm_apply hP hq.contDiffOn hu hx (by exact_mod_cast hjn)).trans ?_
    calc
      _ ≤ ∑ i ∈ range (j+1), (n.factorial:ℝ)*2^n*D^j := by
        apply sum_le_sum
        intro i hi
        have hij : i≤j := by simpa using mem_range.mp hi
        have hchoose : (j.choose i:ℝ)≤2^n := by exact_mod_cast (Nat.choose_le_two_pow j i).trans (Nat.pow_le_pow_right (by omega : 0<2) hjn)
        by_cases h0 : j-i=0
        · rw [h0,hq0,norm_zero,mul_zero]
          positivity
        by_cases h1 : j-i=1
        · rw [h1]
          calc
            _ ≤ (j.choose i:ℝ)*((n.factorial:ℝ)*D*D^i)*1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hPb i hij) (by positivity)) hq1 (norm_nonneg _) (by positivity)
            _ ≤ 2^n*((n.factorial:ℝ)*D*D^i)*1 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hchoose (by positivity)) (by norm_num)
            _ = _ := by
              rw [show j=i+1 by omega,pow_succ]
              ring
        · rw [hqz (j-i) (by omega) (by omega),norm_zero,mul_zero]; positivity
      _ = (j+1:ℕ)*(n.factorial:ℝ)*2^n*D^j := by simp; ring
      _ ≤ _ := by
        have hh : (j+1:ℝ)≤n+1 := by exact_mod_cast (show j+1≤n+1 by omega)
        calc
          _ = (j+1:ℝ)*((n.factorial:ℝ)*2^n*D^j) := by push_cast; ring
          _ ≤ (n+1:ℝ)*((n.factorial:ℝ)*2^n*D^j) := mul_le_mul_of_nonneg_right hh (by positivity)
          _ = _ := by push_cast; ring
  have he : (fun ξ=>b (ψ ξ)+Q (ψ ξ) ξ)=fun ξ=>(g ∘ ψ) ξ+P ξ (q ξ) := by
    funext ξ
    unfold g P q
    simp [map_sub]
  rw [he,fun_iteratedFDerivWithin_add_apply ((hg.comp_contDiffOn hψ).of_le (by exact_mod_cast hjn) x hx)
    ((hP.clm_apply hq.contDiffOn).of_le (by exact_mod_cast hjn) x hx) hu hx]
  exact (norm_add_le _ _).trans ((add_le_add hgb' hterm).trans_eq (by ring))

end RieszChaos.ProofsB
