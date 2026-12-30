module

public import RieszChaos.ProofsB.Mid.MidModeSum

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs MeasureTheory Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- General projection estimate for arbitrary independent tuples. Every
mark not in l is assumed centered. The cost of integrating |S|
marks is precisely N^|S| in the squared normalized n=4 estimate. -/
theorem mid_projection_general {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {N n : ℕ} (V : (Fin n→X)→ℝ) (hV : MidRegular V)
    (l : List (Fin n)) (hl : l.Nodup) (hc : ∀ a∉l,midP μ a V=0) :
    ∫ Z : Fin N→X,(∑ p : Fin n→Fin N,beTuple V p Z)^2 ∂(Measure.pi fun _ : Fin N=>μ)≤
      (l.toFinset.powerset.card:ℝ)*(Nat.factorial n:ℝ)*
      ∑ s ∈ l.toFinset.powerset, (N:ℝ)^(n+s.card)*
        (∫ z,midRaw μ s V l z^2 ∂(Measure.pi fun _ : Fin n=>μ)) := by
  classical
  let S := l.toFinset.powerset
  let F (s : Finset (Fin n)) (Z : Fin N→X) := ∑ p : Fin n→Fin N,beTuple (midMode μ s V l) p Z
  let R (s : Finset (Fin n)) := ∫ z,midRaw μ s V l z^2 ∂(Measure.pi fun _ : Fin n=>μ)
  let ρ := Measure.pi fun _ : Fin N=>μ
  have hmode (s : Finset (Fin n)) (hs : s∈S) :
      (∫ Z,F s Z^2 ∂ρ)≤(Nat.factorial n:ℝ)*(N:ℝ)^(n+s.card)*R s := by
    obtain ⟨⟨hm,B,hB,hb⟩,hcond,hc'⟩ := midMode_constraints μ s V hV l
    have hI (a : Fin n) (ha : a∈s) (z : Fin n→X) (x : X) :
        midMode μ s V l (Function.update z a x)=midMode μ s V l z := by
      have hal : a∈l := by simpa using (Finset.mem_powerset.mp hs) ha
      have h := hcond a hal
      rw [if_pos ha] at h
      obtain ⟨_,_,hconst,_⟩ := midP_basic μ a _ hm hb
      simpa only [h] using hconst z x
    have hC (a : Fin n) (ha : a∉s) (z : Fin n→X) :
        midP μ a (midMode μ s V l) z=0 := by
      by_cases hal:a∈l
      · simpa [ha] using congrFun (hcond a hal) z
      · exact congrFun (hc' a (hc a hal)) z
    have H := mid_mode_moment (μ:=μ) (N:=N) s _ hm hB hb hI hC
    exact H.trans (mul_le_mul_of_nonneg_left (midMode_norm_le μ s hV l) (by positivity))
  have hfi (s : Finset (Fin n)) : Integrable (fun Z=>F s Z^2) ρ := by
    obtain ⟨⟨hm,B,hB,hb⟩,_,_⟩ := midMode_constraints μ s V hV l
    have hfI : Integrable (fun z=>midMode μ s V l z^2) (Measure.pi fun _ : Fin n=>μ) :=
      (integrable_const (B^2)).mono' (hm.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun z=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hb z) 2)
    unfold F
    simp_rw [sq,Finset.sum_mul_sum]
    exact integrable_finsetSum _ (fun p _=>integrable_finsetSum _ (fun q _=>be_integrable_mul_tuple hm hfI p q))
  have hsum (Z : Fin N→X) : (∑ p : Fin n→Fin N,beTuple V p Z)=∑ s ∈ S,F s Z := by
    unfold F
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p hp
    unfold beTuple
    split_ifs with h
    · exact (midMode_sum μ V l hl _).symm
    · simp
  have hmono (Z : Fin N→X) : (∑ s ∈ S,F s Z)^2 ≤ (S.card:ℝ)*∑ s ∈ S,F s Z^2 := by
    exact sq_sum_le_card_mul_sum_sq
  have hVint : Integrable (fun Z : Fin N→X=>(∑ p : Fin n→Fin N,beTuple V p Z)^2) ρ := by
    obtain ⟨hm,B,hB,hb⟩ := hV
    have hfI : Integrable (fun z=>V z^2) (Measure.pi fun _ : Fin n=>μ) :=
      (integrable_const (B^2)).mono' (hm.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun z=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hb z) 2)
    simp_rw [sq,Finset.sum_mul_sum]
    exact integrable_finsetSum _ (fun p _=>integrable_finsetSum _ (fun q _=>be_integrable_mul_tuple hm hfI p q))
  have H := integral_mono hVint ((integrable_finsetSum S (fun s _=>hfi s)).const_mul (S.card:ℝ))
    (fun Z=>by rw [hsum]; exact hmono Z)
  rw [integral_const_mul,integral_finsetSum S (fun s _=>hfi s)] at H
  refine H.trans ?_
  calc _ ≤ (S.card:ℝ)*∑ s∈S,(Nat.factorial n:ℝ)*(N:ℝ)^(n+s.card)*R s :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hmode) (by positivity)
    _ = _ := by
      change (S.card:ℝ) * (∑ s∈S,(Nat.factorial n:ℝ)*(N:ℝ)^(n+s.card)*R s) = (S.card:ℝ)*(Nat.factorial n:ℝ)*∑ s∈S,(N:ℝ)^(n+s.card)*R s
      simp_rw [mul_assoc,Finset.mul_sum]

end RieszChaos.ProofsB
