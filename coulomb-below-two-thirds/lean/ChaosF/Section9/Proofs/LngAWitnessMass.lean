module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section9.Proofs.LngAWitnessScale
public import ChaosF.Section9.Proofs.LngAWitnessRaw
public import Mathlib.MeasureTheory.Measure.Real

/-! # Mass of the exceptional source witnesses, including the secondary group -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 MeasureTheory Set
open scoped ENNReal

lemma lngA_witness_mass (T pad Cf cf : ℝ) (m₀ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ f, BaseData T pad Cf cf f →
      ∀ φ, ReferenceFlow T pad f φ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → sc xT N ≤ pad/6 →
      ∀ t₀ ∈ Icc 0 T, ∀ K : ℝ, 1 ≤ K → ∀ S : Set Phase,
        let ν := RepulsiveChaos.markLaw f t₀
        let R := C * (K^12 * sc lngA_wexp N) * (N * (ν S).toReal)
        (N:ℝ)^2 * (Measure.pi (fun _ : Fin 2 => ν) (lngA_wpairs φ t₀ N K S)).toReal ≤ R ∧
        (N:ℝ)^3 * (Measure.pi (fun _ : Fin 3 => ν) (lngA_wtriples φ t₀ N K S)).toReal ≤ R ∧
        (N:ℝ)^4 * (Measure.pi (fun _ : Fin 4 => ν) (lngA_wquads φ t₀ N m₀ K S)).toReal ≤ R := by
  obtain ⟨b, hb, hbox⟩ := lngA_box_cost T pad Cf cf m₀
  obtain ⟨m, hm, N₀, hmeet⟩ := lngA_secondary_cost T pad Cf cf
  let c := sp_meet_C Cf
  have hc : 0 < c := sp_meet_C_pos _
  let C := c + (c*m+c*c) + c*m*b
  refine ⟨C,by unfold C; positivity,N₀,?_⟩
  intro f hf φ hφ N hN₀ hN hs t₀ ht K hK S
  have hN1 : 1 ≤ N := by omega
  have hH : 2 * sc xT N < pad := by linarith [hf.pad_pos]
  let ν := RepulsiveChaos.markLaw f t₀
  let B := lngA_B m₀ N
  let M := lngA_M φ N t₀
  have hwin : t₀ ∈ paddedWindow T pad := ⟨by linarith [ht.1, hf.pad_pos], by linarith [ht.2, hf.pad_pos]⟩
  let _ : IsProbabilityMeasure ν := (dns_markLaw_facts hf.toDensData t₀ hwin).1
  have hB : MeasurableSet B := lngA_box_measurable _ _
  have hM : MeasurableSet M := lngA_meet_measurable T pad f φ hφ hf.pad_pos hf.T_pos t₀ ht N hH _ _
  have hBcost (z : Phase) : ν {y | (z, y) ∈ B} ≤ ENNReal.ofReal (b / N) := by
    have he : {y | (z, y) ∈ B} = {y : Phase |
        ‖y.1 - z.1‖ ≤ (m₀ : ℝ) * (200 * sc (xT + xr) N) ∧
        ‖y.2 - z.2‖ ≤ (m₀ : ℝ) * (100 * sc xr N)} := by
      ext y
      simp only [B, lngA_B, mem_ofPred_eq]
      rw [norm_sub_rev z.1 y.1, norm_sub_rev z.2 y.2]
    rw [he]
    exact hbox f hf φ hφ N hN t₀ ht z
  have hMcost (z : Phase) : ν {y | (z, y) ∈ M} ≤ ENNReal.ofReal (m * sc xrho N / N) := by
    have he : {y | (z, y) ∈ M} = {y : Phase | ∃ u ∈ Icc 0 (2 * sc xT N),
        ‖(ref φ t₀ u y).1 - (ref φ t₀ u z).1‖ ≤ 100 * sc (xT + xD) N ∧
        ‖(ref φ t₀ u y).2 - (ref φ t₀ u z).2‖ ≤ 10 * sc xs N} := by
      ext y
      unfold M lngA_M
      simp only [mem_ofPred_eq]
      constructor
      · rintro ⟨u, hu, h₁, h₂⟩
        exact ⟨u, hu, by rwa [norm_sub_rev], by rwa [norm_sub_rev]⟩
      · rintro ⟨u, hu, h₁, h₂⟩
        exact ⟨u, hu, by rwa [norm_sub_rev], by rwa [norm_sub_rev]⟩
    rw [he]
    exact hmeet f hf φ hφ N hN₀ (by omega) t₀ ht z
  let A := fun x => lngA_wedge φ t₀ N K x
  let p := fun x => c*K^6 * sc (3*xT+2*x+4*xVd) N
  have hA (x) : MeasurableSet (A x) :=
    lngA_wedge_meas T pad f φ hφ hf.pad_pos hf.T_pos t₀ ht N hH K x
  have hp (x) : 0 ≤ p x := by unfold p sc; positivity
  have hcost (x : ℝ) (hx : x ≤ xVd) (z : Phase) :
      ν {y | (z,y) ∈ A x} ≤ ENNReal.ofReal (p x) :=
    lngA_wedge_mass hf hφ hN1 hs ht z K x (by linarith) hx
  have hf₀ := hcost xf (by norm_num [xf,xVd,eta])
  have hD := hcost xD (by norm_num [xD,xVd,eta])
  have hDd := hcost xDd (by norm_num [xDd,xVd,eta])
  have hmx : 0 ≤ m * sc xrho N / N := by unfold sc; positivity
  have h₂ := (lngA_witness_short ν S _ _ (hA xf) (hA xDd) _ _ (hp _) (hp _) hf₀ hDd N).1
  have h₃ := (lngA_witness_short ν S _ _ (hA xf) hM _ _ (hp _) hmx hf₀ hMcost N).2
  have h₃' := (lngA_witness_short ν S _ _ (hA xD) (hA xf) _ _ (hp _) (hp _) hD hf₀ N).2
  have h₄ := lngA_witness_four ν S _ _ _ (hA xf) hB hM _ _ _ (hp _) (by positivity) hmx
    hf₀ hBcost hMcost N
  obtain ⟨hd,hf',hg,hi⟩ := lngA_witness_scale hN1 K c b m hK hc hb hm
  let W := K^12 * sc lngA_wexp N
  let X := N * (ν S).toReal
  have hX : 0 ≤ X := by unfold X; positivity
  have hW : 0 ≤ W := by unfold W sc; positivity
  have bound {q k : ℝ} (hq : q ≤ k * W) (hk : k ≤ C) : X*q ≤ C * W * X := by
    rw [mul_comm X]
    exact mul_le_mul_of_nonneg_right (hq.trans (mul_le_mul_of_nonneg_right hk hW)) hX
  refine ⟨h₂.trans (bound hd ?_),?_,h₄.trans (bound hi ?_)⟩
  · unfold C
    linarith [mul_pos hc hm,mul_pos hc hc,mul_pos (mul_pos hc hm) hb]
  · let F := {y : Fin 3 → Phase | y 0 ∈ S ∧ (y 0,y 1) ∈ A xf ∧ (y 1,y 2) ∈ M}
    let G := {y : Fin 3 → Phase | y 0 ∈ S ∧ (y 0,y 1) ∈ A xD ∧ (y 1,y 2) ∈ A xf}
    let μ := Measure.pi (fun _ : Fin 3 => ν)
    have he : lngA_wtriples φ t₀ N K S = F ∪ G := by
      ext y
      simp only [lngA_wtriples,F,G,A,M,mem_union,mem_ofPred_eq,and_or_left]
    change (N:ℝ)^3 * (μ (lngA_wtriples φ t₀ N K S)).toReal ≤ _
    rw [he]
    refine (mul_le_mul_of_nonneg_left (measureReal_union_le (μ := μ) F G)
      (by positivity : 0 ≤ (N:ℝ)^3)).trans ?_
    rw [mul_add]
    refine (add_le_add h₃ h₃').trans ?_
    rw [← mul_add]
    apply bound
    · rw [add_mul]
      exact add_le_add hf' hg
    · unfold C
      linarith [mul_pos (mul_pos hc hm) hb]
  · unfold C
    linarith [mul_pos hc hm,mul_pos hc hc]

end ChaosF.Proofs
