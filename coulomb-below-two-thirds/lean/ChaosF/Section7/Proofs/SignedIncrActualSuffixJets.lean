module

public import ChaosF.Section7.Proofs.SignedIncrActualSuffixRow
public import ChaosF.Section7.Proofs.SignedIncrGateSuffix

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory Metric S6 ChaosF.Proofs
open scoped ContDiff

/-- Sum the actual differentiated offset rows against their retained
coarse budgets. The positive gate witness need not be at the probe
offset, nor at any of the current freezings. -/
theorem signed_incr_actual_suffix_jets (Cf pad : ℝ) (hCf : 0 ≤ Cf) (hpad : 0<pad) (Bs : ℕ → ℝ) :
    ∃ K K₀ : ℝ, 0<K ∧ 0<K₀ ∧ ∀ {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (P : Prof) (T cf : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N) (hP : F.P.Ok)
    {Λ : ℝ} (hL : L.Ok F Λ) (ho : L.Outer)
    (hτ : 0<scTau N) (hτs : scTau N ≤ min 1 (pad/2))
    (hR : 0<scRf N) (hRτ : scRf N ≤ scTau N)
    (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
    (hsmall : 2*K₀*scTau N*T0 L ≤ scRf N) (hΓ : 250/gz 2 N  ≤  1)
    (Zh : Config N) (ξ ζ : Fin N → Pos) (hξ : ∀ l, ‖ξ l‖ ≤ 1) (hζ : ∀ l, ‖ζ l‖ ≤ 1)
    (e i j : Fin N) (hm : 0<F.mult L.I.a (shift Zh ζ) i j)
    (t : ℝ) (ht : t ∈ Icc L.I.b L.T'),
    let Z := signedIncrRawProbe Zh ξ e
    let Q := fun x => Qhat F L χ Zh (Z x) i j t
    ContDiffOn ℝ 2 Q (ball 0 3) ∧
      ∀ x ∈ ball (0:Pos) 3, ∀ n  ≤  (2:ℕ),
        ‖iteratedFDeriv ℝ n Q x‖  ≤  K*(dprime F L χ Zh i j+dprime F L χ Zh j i) := by
  obtain ⟨K,K₀,hK,hK₀,hrow⟩ := signed_incr_actual_suffix_row Cf pad hCf hpad Bs
  refine ⟨K,K₀,hK,hK₀,?_⟩
  intro F N L χ P T cf h hP Λ hL ho hτ hτs hR hRτ hexp hsmall hΓ Zh ξ ζ hξ hζ e i j hm t ht
  let S := ball (0:Pos) 3
  let Z := signedIncrRawProbe Zh ξ e
  let U := fun x l u => Uhat F L χ Zh (Z x) l u
  let Y := fun a k x u => (F.rel L.I.a (Z x) a k u).1
  let G := fun a k x => ∫ u in L.I.b..t,(t-u) •
    (F.KR (Y a k x u+U x a u-U x k u)-F.KR (Y a k x u))
  let H := fun a b x => shiftQ F L (U x) (Z x) a b t
  let τ := scTau N
  let q := charge N
  have hq : 0 ≤ q := by unfold q charge; positivity
  have h₁ (a b : Fin N) :
      0<F.mult L.I.a (shift Zh ζ) a b →
      ContDiffOn ℝ 2 (H a b) S ∧ ∀ x ∈ S, ∀ n  ≤  (2:ℕ),
        ‖iteratedFDeriv ℝ n (H a b) x‖  ≤  K*dprime F L χ Zh a b := by
    intro ha
    let I := (Finset.univ.erase a).erase b
    let J := Icc L.I.b L.T'
    let W := fun k u => ((scRf N+‖(F.rel L.I.a Zh a k u).1‖)^3)⁻¹
    let v := fun k => ‖Jhat F L χ Zh a‖+‖Jhat F L χ Zh k‖
    have hG (k : Fin N) := hrow L χ P T cf h hL ho hτ hτs hR hRτ hexp hsmall Zh ξ hξ e a k t ht
    have hsum : ContDiffOn ℝ 2 (fun x => ∑ k ∈ I,G a k x) S :=
      ContDiffOn.sum (fun k _ => (hG k).1)
    change ContDiffOn ℝ 2 (fun x => q • ∑ k ∈ I,G a k x) S ∧
      ∀ x ∈ S, ∀ n ≤ 2, ‖iteratedFDeriv ℝ n (fun x => q • ∑ k ∈ I,G a k x) x‖  ≤  _
    refine ⟨hsum.const_smul q,?_⟩
    intro x hx n hn
    have hct (k : Fin N) (_ : k ∈ I) : ContDiffAt ℝ n (G a k) x :=
      (((hG k).1).of_le (by exact_mod_cast hn)).contDiffAt (isOpen_ball.mem_nhds hx)
    rw [iteratedFDeriv_const_smul_apply' ((hsum.of_le (by exact_mod_cast hn)).contDiffAt
      (isOpen_ball.mem_nhds hx)),norm_smul,Real.norm_of_nonneg hq,
      iteratedFDeriv_fun_sum_apply hct]
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun k hk => (hG k).2 x hx n hn)) hq).trans_eq ?_
    unfold dprime
    change q*(∑ k ∈ I,K*τ^2*v k*(∫ u in J,W k u)) =
      K*(τ*(∑ k ∈ I,Hw F L Zh a k*v k))
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hh := (signed_incr_uncapped_from_gate L Zh ζ P Bs T pad Cf cf h hP hL hexp hζ
      hR hΓ a b ha k hk).1
    rw [Hw,min_eq_right hh]
    unfold Pred.Bw τ q J W
    ring
  have hm' : 0<F.mult L.I.a (shift Zh ζ) j i := by
    rw [cap_mult_symm]
    exact hm
  obtain ⟨hi,hib⟩ := h₁ i j hm
  obtain ⟨hj,hjb⟩ := h₁ j i hm'
  change ContDiffOn ℝ 2 (fun x => H i j x-H j i x) S ∧ _
  refine ⟨hi.sub hj,?_⟩
  intro x hx n hn
  change ‖iteratedFDeriv ℝ n (fun x => H i j x-H j i x) x‖  ≤  _
  rw [fun_iteratedFDeriv_sub_apply
    ((hi.of_le (by exact_mod_cast hn)).contDiffAt (isOpen_ball.mem_nhds hx))
    ((hj.of_le (by exact_mod_cast hn)).contDiffAt (isOpen_ball.mem_nhds hx))]
  exact (norm_sub_le _ _).trans ((add_le_add (hib x hx n hn) (hjb x hx n hn)).trans_eq (by ring))

end ChaosF.S7
