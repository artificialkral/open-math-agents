import HaslerEisensteinResidues

open NumberField Finset
namespace HaslerNoncubeWitness
open private real_unit star_sum from HaslerEisensteinJacobi
open private normalized_obstruction from HaslerEisensteinResidues
attribute [local instance] IsCyclotomicExtension.Rat.three_pid

private theorem residues {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
    {q : ℕ} [Fact q.Prime] (hq : q≠2) (hd : 3∣q-1) {x : ZMod q} (hX : x^3=2)
    (χ : MulChar (ZMod q) (𝓞 K)) (hc : χ^3=1) :
    (2:𝓞 K)∣jacobiSum χ χ-1 ∧ (3:𝓞 K)∣jacobiSum χ χ+1 := by
  have h2 : (2:ZMod q)≠0 := by
    intro h
    have hp := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
    exact hq ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp hp)
  have hx : x≠0 := by rintro rfl; simp at hX; exact h2 hX.symm
  have hχ : χ 2=1 := by
    rw [←hX,map_pow,←χ.pow_apply' (by decide : 3≠0),hc,MulChar.one_apply (isUnit_iff_ne_zero.mpr hx)]
  have hi : χ ((2:ZMod q)⁻¹)=1 := by
    have H := congrArg χ (inv_mul_cancel₀ h2)
    simpa only [map_mul,hχ,mul_one,map_one] using H
  let I : Ideal (𝓞 K) := Ideal.span {(2:𝓞 K)}
  let φ := Ideal.Quotient.mk I
  have hz : (2:(𝓞 K) ⧸ I)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton (2:𝓞 K)))
  have hm := HaslerCubicJacobi.midpoint hz h2 (χ.ringHomComp φ)
  rw [jacobiSum_ringHomComp,MulChar.ringHomComp_apply,hi,map_one,one_pow] at hm
  refine ⟨Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp
    (show φ (jacobiSum χ χ-1)=0 by rw [map_sub,hm,map_one,sub_self])),?_⟩
  let hμ := (IsCyclotomicExtension.zeta_spec 3 ℚ K).toInteger_isPrimitiveRoot
  obtain ⟨w,_,hw⟩ := exists_jacobiSum_eq_neg_one_add (by decide : 2<3) hc hc
    (by simpa only [ZMod.card] using hd) hμ
  have hr := hμ.geom_sum_eq_zero (by decide : 1<3)
  simp [Finset.sum_range_succ] at hr
  refine ⟨-w*(IsCyclotomicExtension.zeta_spec 3 ℚ K).toInteger,?_⟩
  rw [hw]; linear_combination w*hr

/-- Over a split prime at which 2 is a cube, both conjugate cubic Jacobi
factors are normalized modulo 2 and 3, irrespective of the order of 2. -/
theorem normalized_of_cube {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
    {q : ℕ} (hp : q.Prime) (ho : q≠2) (hdiv : 3∣q-1) {x : ZMod q} (hx : x^3=2) :
    ∃ J L : 𝓞 K, (q:𝓞 K)=J*L ∧ Prime J ∧ Prime L ∧
      (2:𝓞 K)∣J-1 ∧ (2:𝓞 K)∣L-1 ∧ (3:𝓞 K)∣J+1 ∧ (3:𝓞 K)∣L+1 := by
  let : Fact q.Prime := ⟨hp⟩
  let hζ := IsCyclotomicExtension.zeta_spec 3 ℚ K
  obtain ⟨χ,hχ⟩ := MulChar.exists_mulChar_orderOf (ZMod q)
    (by simpa only [ZMod.card] using hdiv) hζ.toInteger_isPrimitiveRoot
  have hc : χ^3=1 := hχ ▸ pow_orderOf_eq_one χ
  have hJ := residues ho hdiv hx χ hc
  have hL := residues ho hdiv hx χ⁻¹ (by rw [inv_pow,hc,inv_one])
  let J := jacobiSum χ χ
  let L := jacobiSum χ⁻¹ χ⁻¹
  obtain ⟨σ⟩ := (inferInstance : Nonempty (K →+* ℂ))
  let φ := σ.comp (algebraMap (𝓞 K) K)
  have hinj : Function.Injective φ := σ.injective.comp (IsFractionRing.injective (𝓞 K) K)
  let ψ := χ.ringHomComp φ
  have hψ : ψ≠1 := (MulChar.ringHomComp_ne_one_iff hinj).mpr
    (by intro h; rw [h,orderOf_one] at hχ; omega)
  have hψ2 : ψ*ψ≠1 := by
    change χ.ringHomComp φ * χ.ringHomComp φ ≠ 1
    rw [←MulChar.ringHomComp_mul]
    apply (MulChar.ringHomComp_ne_one_iff hinj).mpr
    intro H
    have hd := orderOf_dvd_of_pow_eq_one (show χ^2=1 by simpa [pow_two] using H)
    rw [hχ] at hd; omega
  have hchar : ringChar ℂ≠ringChar (ZMod q) := by
    rw [ringChar.eq_zero,ringChar.eq (ZMod q) q]; exact hp.ne_zero.symm
  have hprod' : φ J * φ L=(q:ℂ) := by
    dsimp only [J,L]
    rw [←jacobiSum_ringHomComp,←jacobiSum_ringHomComp]
    simpa only [ψ,ZMod.card,MulChar.ringHomComp_inv] using jacobiSum_mul_jacobiSum_inv hchar hψ hψ hψ2
  have hprod : J*L=(q:𝓞 K) := hinj (by simpa only [map_mul,map_natCast] using hprod')
  have hconj : star (φ J)=φ L := by
    dsimp only [J,L]
    rw [←jacobiSum_ringHomComp,←jacobiSum_ringHomComp,←MulChar.ringHomComp_inv]
    exact star_sum (χ.ringHomComp φ)
  have hne : (q:ℂ)≠1 := by exact_mod_cast hp.ne_one
  have obstruction (a b : 𝓞 K) (hc : (3:𝓞 K)∣a+1) (hs : star (φ a)=φ b)
      (hm : φ a * φ b=(q:ℂ)) : ¬ IsUnit a := by
    intro hu
    rcases real_unit hζ hu hc with h|h <;> rw [h] at hs hm <;>
      simp only [map_one,map_neg,star_one,star_neg] at hs hm <;> rw [←hs] at hm <;>
      exact hne (by simpa using hm.symm)
  have hnJ := obstruction J L hJ.2 hconj hprod'
  have hnL := obstruction L J hL.2 (by rw [←hconj,star_star]) ((mul_comm (φ L) (φ J)).trans hprod')
  obtain ⟨hj,hl⟩ := HaslerEisensteinPrime.factors hp hprod hnJ hnL
  exact ⟨J,L,hprod.symm,hj,hl,hJ.1,hL.1,hJ.2,hL.2⟩

/-- A divisor whose residues cannot be normalized forces a prime at
which 2 lies outside the subgroup of cubes. -/
theorem witness {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
    {N : ℕ} (hN : 0<N) (hs : ∀ q : ℕ, q.Prime → q∣N → q≠2 ∧ 3∣q-1)
    {α : 𝓞 K} (hα : α∣(N:𝓞 K))
    (hbad : ∀ (u : (𝓞 K)ˣ) (β : 𝓞 K), α=(u:𝓞 K)*β →
      (2:𝓞 K)∣β-1 → (∃ n : ℤ,(3:𝓞 K)∣β-(n:𝓞 K)) → False) :
    ∃ q : ℕ, q.Prime ∧ q∣N ∧ ¬∃ x : ZMod q, x^3=2 := by
  by_contra h
  have split (q : ℕ) (hp : q.Prime) (hd : q∣N) :
      ∃ J L : 𝓞 K, (q:𝓞 K)=J*L ∧ Irreducible J ∧ Irreducible L ∧
        (2:𝓞 K)∣J-1 ∧ (2:𝓞 K)∣L-1 ∧ (3:𝓞 K)∣J+1 ∧ (3:𝓞 K)∣L+1 := by
    obtain ⟨x,hx⟩ : ∃ x : ZMod q, x^3=2 := by
      by_contra hn
      exact h ⟨q,hp,hd,hn⟩
    have hc := hs q hp hd
    obtain ⟨J,L,he,hJ,hL,hj2,hl2,hj3,hl3⟩ :=
      normalized_of_cube (K:=K) hp hc.1 hc.2 hx
    exact (show ∃ J L : 𝓞 K, (q:𝓞 K)=J*L ∧ Irreducible J ∧ Irreducible L ∧
      (2:𝓞 K)∣J-1 ∧ (2:𝓞 K)∣L-1 ∧ (3:𝓞 K)∣J+1 ∧ (3:𝓞 K)∣L+1 from
      ⟨J,L,he,hJ.irreducible,hL.irreducible,hj2,hl2,hj3,hl3⟩)
  obtain ⟨u,β,hu,hβ,n,_,hn⟩ := HaslerEisensteinTransfer.transfer hN split hα
  exact hbad u β hu hβ ⟨n,hn⟩

/-- A noncube in a cyclic residue field retains the full 3-primary
part of the order of the multiplicative group. -/
theorem full_three_part {q : ℕ} (hp : q.Prime) (hc : ¬∃x : ZMod q, x^3=2) :
    ∀ s : ℕ, 3^s ∣ q-1 → 3^s ∣ orderOf (2:ZMod q) := by
  let : Fact q.Prime := ⟨hp⟩
  have h2 : (2:ZMod q)≠0 := by
    intro h
    exact hc ⟨0,by rw [h,zero_pow (by decide : 3≠0)]⟩
  let y := Units.mk0 (2:ZMod q) h2
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α:=(ZMod q)ˣ)
  have hcard : orderOf g=q-1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg,Nat.card_eq_fintype_card,ZMod.card_units]
  obtain ⟨n,_,hn⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp (hg y))
  have h3 : ¬3∣n := by
    rintro ⟨v,hv⟩
    exact hc ⟨((g^v : (ZMod q)ˣ):ZMod q),by
      change _ = (y:ZMod q)
      rw [←Units.val_pow_eq_pow_val,←pow_mul,mul_comm v 3,←hv,hn]⟩
  intro s hs
  have hcop := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_left s
  have H : (3^s).Coprime ((q-1).gcd n) := hcop.of_dvd_right (Nat.gcd_dvd_right _ _)
  change _ ∣ orderOf (y:ZMod q)
  rw [orderOf_units,←hn,orderOf_pow,hcard]
  apply H.dvd_of_dvd_mul_right
  rwa [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]

open HaslerEisensteinCube HaslerEisensteinResidues
open HaslerBinaryCubic (N)
local instance : IsCyclotomicExtension {3} ℚ K := by
  let : NeZero ((3:ℕ):ℚ) := ⟨by norm_num⟩
  exact CyclotomicField.isCyclotomicExtension (n:=3) (K:=ℚ)

/-- Across all twelve classes, a single prime simultaneously obstructs
the cubic residue and attains the full 3-part of q−1. -/
theorem twelve_classes {a b : ℕ} (hab : a.Coprime b) (hc : residue a b ∈ obstructed) :
    ∃ q : ℕ, q.Prime ∧ q∣N a b ∧ (¬∃x : ZMod q, x^3=2) ∧
      (∀ s : ℕ, 3^s∣q-1 → 3^s∣orderOf (2:ZMod q)) := by
  suffices H : ∃ q : ℕ, q.Prime ∧ q∣N a b ∧ ¬∃x : ZMod q, x^3=2 by
    obtain ⟨q,hp,hd,hx⟩ := H
    exact ⟨q,hp,hd,hx,full_three_part hp hx⟩
  have hn := (coprime_six_iff a b).mpr (class_certificate.1 hc)
  have hpos : 0<N a b := by
    by_contra! hh
    have he : N a b=0 := by omega
    simp [he] at hn
  obtain hl | hr := (Finset.mem_filter.mp hc).2
  · exact HaslerNoncubeWitness.witness hpos (fun _ hp hd ↦ prime_split hab hn hp hd)
      (HaslerBinaryCubic.eisenstein_dvd a b) (normalized_obstruction hl)
  · have hsym : N a b=N b a := by simp [HaslerBinaryCubic.N,Nat.add_comm,Nat.mul_comm]
    rw [hsym] at hn hpos ⊢
    exact HaslerNoncubeWitness.witness hpos (fun _ hp hd ↦ prime_split hab.symm hn hp hd)
      (HaslerBinaryCubic.eisenstein_dvd b a) (normalized_obstruction hr)

end HaslerNoncubeWitness
#print axioms HaslerNoncubeWitness.normalized_of_cube
#print axioms HaslerNoncubeWitness.witness
#print axioms HaslerNoncubeWitness.full_three_part
#print axioms HaslerNoncubeWitness.twelve_classes