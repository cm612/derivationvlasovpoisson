module
public import ChaosF.Section5.Proofs.CentralTrapPairSum

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical

theorem central_trap_pair_error {ι V : Type} [NormedAddCommGroup V]
    (T : V×V→ℝ) (K : ℝ) (hK : 0≤K)
    (hval : ∀ x, |T x|≤K*(centralCapNorm x)^3)
    (hsec : ∀ x y, |T x-T y|≤K*(max (centralCapNorm x) (centralCapNorm y))^2*centralCapNorm (x-y))
    (J₁ J₂ : Finset ι) (a₁ a₂ : ι→V) (b₁ b₂ e₁ e₂ : V) (L R₁ R₂ : ℝ) (hL : 1≤L)
    (hJ₁ : (J₁.card:ℝ)≤L) (hJ₂ : (J₂.card:ℝ)≤L)
    (herr₁ : ‖e₁-(b₁+∑ i∈J₁,a₁ i)‖≤R₁) (herr₂ : ‖e₂-(b₂+∑ i∈J₂,a₂ i)‖≤R₂) :
    let g₁ := centralCapNorm b₁
    let g₂ := centralCapNorm b₂
    let z₁ := fun i=>centralCapNorm (a₁ i)
    let z₂ := fun i=>centralCapNorm (a₂ i)
    let D₁ := ∑ i∈J₁,(z₁ i)^2
    let D₂ := ∑ i∈J₂,(z₂ i)^2
    let Z₁ := ∑ i∈J₁,z₁ i
    let Z₂ := ∑ i∈J₂,z₂ i
    let B₁ := ∑ i∈J₁,(z₁ i)^2*(∑ k∈J₁.erase i,z₁ k)
    let B₂ := ∑ i∈J₂,(z₂ i)^2*(∑ k∈J₂.erase i,z₂ k)
    let ρ₁ := min 1 R₁
    let ρ₂ := min 1 R₂
    |T (e₁,e₂)-(∑ i∈J₁,T (a₁ i,0))-(∑ i∈J₂,T (0,a₂ i))|≤
      2*K*(2*L+1)^3*(ρ₁+ρ₂+g₁^3+g₂^3+(g₁+g₂)*(D₁+D₂)+B₁+B₂+D₁*Z₂+D₂*Z₁) := by
  intro g₁ g₂ z₁ z₂ D₁ D₂ Z₁ Z₂ B₁ B₂ ρ₁ ρ₂
  let s : V×V := (b₁+∑ i∈J₁,a₁ i,b₂+∑ i∈J₂,a₂ i)
  have hρ₁ : 0≤ρ₁ := le_min zero_le_one ((norm_nonneg _).trans herr₁)
  have hρ₂ : 0≤ρ₂ := le_min zero_le_one ((norm_nonneg _).trans herr₂)
  have he : centralCapNorm ((e₁,e₂)-s)≤ρ₁+ρ₂ := by
    rw [show (e₁,e₂)-s=(e₁-s.1,e₂-s.2) by rfl,central_cap_pair]
    exact max_le ((min_le_min le_rfl herr₁).trans (le_add_of_nonneg_right hρ₂))
      ((min_le_min le_rfl herr₂).trans (le_add_of_nonneg_left hρ₁))
  have hM : max (centralCapNorm (e₁,e₂)) (centralCapNorm s)≤1 := max_le (central_cap_le_one _) (central_cap_le_one _)
  have hM0 : 0≤max (centralCapNorm (e₁,e₂)) (centralCapNorm s) := (central_cap_nonneg _).trans (le_max_left _ _)
  have hT := (hsec (e₁,e₂) s).trans (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_one₀ hM0 hM) hK) he
    (central_cap_nonneg _) (by positivity))
  have hrow := central_trap_pair_sum T K hK hval hsec J₁ J₂ a₁ a₂ b₁ b₂ L hL hJ₁ hJ₂
  have htri := abs_add_le (T (e₁,e₂)-T s) (T s-(∑ i∈J₁,T (a₁ i,0))-(∑ i∈J₂,T (0,a₂ i)))
  have hmul := mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=3) (show 1≤2*L+1 by linarith))
    (show 0≤K*(ρ₁+ρ₂) by positivity)
  have hmul' : 0≤K*(2*L+1)^3*(ρ₁+ρ₂) := by positivity
  dsimp only at hrow
  change _ ≤ 2*K*(2*L+1)^3*(ρ₁+ρ₂+g₁^3+g₂^3+(g₁+g₂)*(D₁+D₂)+B₁+B₂+D₁*Z₂+D₂*Z₁)
  rw [show T (e₁,e₂)-(∑ i∈J₁,T (a₁ i,0))-(∑ i∈J₂,T (0,a₂ i))=
    T (e₁,e₂)-T s+(T s-(∑ i∈J₁,T (a₁ i,0))-(∑ i∈J₂,T (0,a₂ i))) by ring]
  apply htri.trans
  have hrow' : |T s-(∑ i∈J₁,T (a₁ i,0))-(∑ i∈J₂,T (0,a₂ i))|≤
    2*K*(2*L+1)^3*(g₁^3+g₂^3+(g₁+g₂)*(D₁+D₂)+B₁+B₂+D₁*Z₂+D₂*Z₁) := hrow
  nlinarith only [hT,hrow',hmul,hmul']

end ChaosF.Proofs
