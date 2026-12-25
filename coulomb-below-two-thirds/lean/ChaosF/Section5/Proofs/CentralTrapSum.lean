module
public import ChaosF.Section5.Proofs.CentralClipScalar

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical

/-- Cubic defect of a sum of finitely many edges plus a background.
Only capped norms enter the estimate, including in the transition
region and in the case of arbitrarily large individual impulses. -/
theorem central_trap_sum {ι V : Type} [NormedAddCommGroup V]
    (T : V→ℝ) (K : ℝ) (hK : 0≤K)
    (hval : ∀ x, |T x|≤K*(centralCapNorm x)^3)
    (hsec : ∀ x y, |T x-T y|≤K*(max (centralCapNorm x) (centralCapNorm y))^2*centralCapNorm (x-y))
    (J : Finset ι) (a : ι→V) (b : V) (L : ℝ) (hL : 1≤L) (hcard : (J.card:ℝ)≤L) :
    let g := centralCapNorm b
    let z := fun i=>centralCapNorm (a i)
    let D := ∑ i∈J,(z i)^2
    let B := ∑ i∈J,(z i)^2*(∑ k∈J.erase i,z k)
    |T (b+∑ i∈J,a i)-∑ i∈J,T (a i)|≤
      2*K*(L+1)^3*(g^3+g*D+B) := by
  intro g z D B
  let s := b+∑ i∈J,a i
  have hg : 0≤g := central_cap_nonneg _
  have hz (i : ι) : 0≤z i := central_cap_nonneg _
  have hD : 0≤D := sum_nonneg fun i _=>sq_nonneg _
  have hB : 0≤B := sum_nonneg fun i _=>mul_nonneg (sq_nonneg _) (sum_nonneg fun j _=>hz j)
  have hL0 : 0≤L := zero_le_one.trans hL
  have hs : centralCapNorm s≤g+∑ i∈J,z i := (central_cap_add _ _).trans
    (add_le_add_right (central_cap_sum _ _) _)
  have hsum (c : ℝ) (hc : 0≤c) (hmax : ∀ i∈J,z i≤c) : ∑ i∈J,z i≤L*c := by
    calc
      _ ≤ ∑ _i∈J,c := sum_le_sum hmax
      _ = (J.card:ℝ)*c := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard hc
  by_cases hall : ∀ i∈J,z i≤g
  · have hs' : centralCapNorm s≤(L+1)*g := hs.trans (by linarith [hsum g hg hall])
    have hT := (hval s).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (central_cap_nonneg _) hs' 3) hK)
    have hsumT : |∑ i∈J,T (a i)|≤K*L*g^3 := by
      apply (abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ _i∈J,K*g^3 := sum_le_sum fun i hi=>(hval _).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hz i) (hall i hi) 3) hK)
        _ = (J.card:ℝ)*(K*g^3) := by simp
        _ ≤ _ := (mul_le_mul_of_nonneg_right hcard (by positivity : 0≤K*g^3)).trans_eq (by ring)
    have hb := (abs_sub (T s) (∑ i∈J,T (a i))).trans (add_le_add hT hsumT)
    have hp : L≤(L+1)^3 := by
      have h1 : 1≤L+1 := by linarith
      have h2 := one_le_pow₀ (n:=2) h1
      have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0≤L+1)
      nlinarith only [h3]
    have hp' := mul_le_mul_of_nonneg_right hp (by positivity : 0≤K*g^3)
    exact hb.trans (by
      nlinarith only [hp',show 0≤K*(L+1)^3*g*D by positivity,show 0≤K*(L+1)^3*B by positivity])
  push_neg at hall
  obtain ⟨i,hi,hig⟩ := hall
  have hne : J.Nonempty := ⟨i,hi⟩
  obtain ⟨k,hk,hmax⟩ := exists_max_image J z hne
  have hkg : g≤z k := hig.le.trans (hmax i hi)
  have hs' : centralCapNorm s≤(L+1)*z k := hs.trans (by linarith [hsum (z k) (hz k) hmax])
  have hM : max (centralCapNorm s) (centralCapNorm (a k))≤(L+1)*z k :=
    max_le hs' (by change z k≤_; nlinarith only [mul_nonneg hL0 (hz k)])
  have hsplit : s-a k=b+∑ j∈J.erase k,a j := by
    unfold s
    rw [←sum_erase_add J a hk]
    abel
  have hcap : centralCapNorm (s-a k)≤g+∑ j∈J.erase k,z j := by
    rw [hsplit]
    exact (central_cap_add _ _).trans (add_le_add_right (central_cap_sum _ _) _)
  have hT := (hsec s (a k)).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ((central_cap_nonneg s).trans (le_max_left _ _)) hM 2) hK)
    hcap (central_cap_nonneg _) (by positivity))
  have hothers : |∑ j∈J.erase k,T (a j)|≤K*(z k)^2*∑ j∈J.erase k,z j := by
    apply (abs_sum_le_sum_abs _ _).trans
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    apply (hval _).trans
    have hp := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hz j) (hmax j (mem_of_mem_erase hj)) 2) (hz j)
    exact (mul_le_mul_of_nonneg_left hp hK).trans_eq (by ring)
  have hDk : (z k)^2≤D := single_le_sum (fun j _=>sq_nonneg (z j)) hk
  have hBk : (z k)^2*(∑ j∈J.erase k,z j)≤B :=
    single_le_sum (fun j _=>mul_nonneg (sq_nonneg _) (sum_nonneg fun l _=>hz l)) hk
  have he : T s-∑ i∈J,T (a i)=(T s-T (a k))-(∑ j∈J.erase k,T (a j)) := by
    rw [←sum_erase_add J (fun i=>T (a i)) hk]; ring
  change |T s-∑ i∈J,T (a i)|≤_
  rw [he]
  apply (abs_sub _ _).trans
  have hp : 1≤(L+1)^2 := one_le_pow₀ (by linarith)
  have hp' : (L+1)^2≤(L+1)^3 := by
    calc _ ≤ (L+1)^2*(L+1) := by exact le_mul_of_one_le_right (sq_nonneg _) (by linarith)
         _ = _ := by ring
  have hkgD := mul_le_mul_of_nonneg_left hDk hg
  have hsumB := add_le_add hkgD hBk
  have hfactor := mul_le_mul_of_nonneg_left hsumB (by positivity : 0≤K*(L+1)^2)
  have hfactor' := mul_le_mul_of_nonneg_left hBk hK
  have hfactor₂ := mul_le_mul_of_nonneg_right hp (by positivity : 0≤K*B)
  have hfactor₃ := mul_le_mul_of_nonneg_right hp' (by positivity : 0≤K*(g*D+B))
  have h1 : |T s-T (a k)|≤K*(L+1)^2*(g*D+B) :=
    hT.trans ((le_of_eq (by ring)).trans hfactor)
  have h2 : |∑ j∈J.erase k,T (a j)|≤K*B :=
    hothers.trans ((le_of_eq (by ring)).trans hfactor')
  calc
    _ ≤ K*(L+1)^2*(g*D+B)+K*B := add_le_add h1 h2
    _ ≤ K*(L+1)^2*(g*D+B)+(L+1)^2*(K*B) := add_le_add_right (by simpa only [one_mul] using hfactor₂) _
    _ ≤ 2*K*(L+1)^2*(g*D+B) := by
      have hh : K*(L+1)^2*(g*D+B)≥(L+1)^2*(K*B) := by
        have hnn : 0≤K*(L+1)^2*g*D := by positivity
        nlinarith only [hnn]
      nlinarith only [hh]
    _ ≤ 2*K*(L+1)^3*(g*D+B) := by
      have hh := mul_le_mul_of_nonneg_left hfactor₃ (by norm_num : 0≤(2:ℝ))
      nlinarith only [hh]
    _ ≤ _ := by
      have hh : 0≤2*K*(L+1)^3*g^3 := by positivity
      nlinarith only [hh]

end ChaosF.Proofs
