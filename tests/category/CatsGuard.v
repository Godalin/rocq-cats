From Cats Require Import Cat.Core Cat.Cartesian.Core Cat.Product.Core Cat.Terminal.

Set Universe Polymorphism.

Section RelativeOnly.
Context {C : Cat} `{HC : !HasCartesian C}.

(* For an interactive trace, enable [Set Typeclasses Debug] before this
   definition and inspect the result with [Print relative_product]. *)
Definition relative_product := ProductF.

Check eq_refl : relative_product = @ProductF C (HasCartesian_hasProduct HC).
End RelativeOnly.

Section IndependentComponents.
Context {C : Cat} `{HT : !HasTerminal C} `{HP : !HasProduct C}.
Definition inferred_group : {D : Cat & HasCartesian D} := existT HasCartesian _ _.
Check eq_refl : inferred_group = existT HasCartesian C (MakeHasCartesian C HT HP).
End IndependentComponents.

Section SuppliedPack.
Context (P : CartCat).
Definition packed_product := ProductF.
Definition packed_group : HasCartesian P := _.
Check eq_refl : packed_product = @ProductF P (hasProduct P).
Check eq_refl : packed_group = CartCatToHasCartesian P.
End SuppliedPack.

Section NonlocalPackExpression.
Context (mk : bool -> CartCat) (flag : bool).
Definition packed_expression : HasProduct (mk flag) := _.
Definition packed_export : HasCartesian (mk flag) := _.
Check eq_refl : packed_expression = hasProduct (mk flag).
Check eq_refl : packed_export = CartCatToHasCartesian (mk flag).
End NonlocalPackExpression.

Section Missing.
Context (C : Cat).
Timeout 3 Fail Definition missing : HasProduct C := _.
Timeout 3 Fail Definition missing_group : HasCartesian C := _.
End Missing.

(* The choices are not instances. Only the canonical pack supplies them. *)
Module Type CanonicalSource.
Parameter C : Cat.
Parameter T : HasTerminal C.
Parameter P : HasProduct C.

Fail Definition before_registration : HasProduct C := _.
#[local] Canonical selected := MakeCartCat C T P.

Definition canonical_product : HasProduct C := _.
Definition canonical_interface : HasCartesian C := _.
Check eq_refl : canonical_product = hasProduct selected.
Check eq_refl : canonical_interface = CartCatToHasCartesian selected.
End CanonicalSource.
