// Lean compiler output
// Module: BealeCollatz.TrustedCore
// Imports: public import Init public import Mathlib.Data.Nat.Basic public import Mathlib.NumberTheory.Padics.PadicVal.Basic
#include <lean/lean.h>
#if defined(__clang__)
#pragma clang diagnostic ignored "-Wunused-parameter"
#pragma clang diagnostic ignored "-Wunused-label"
#elif defined(__GNUC__) && !defined(__CLANG__)
#pragma GCC diagnostic ignored "-Wunused-parameter"
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-but-set-variable"
#endif
#ifdef __cplusplus
extern "C" {
#endif
lean_object* lp_mathlib_Nat_maxPowDiv(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_TrustedCore_collatzIter(lean_object*, lean_object*);
lean_object* lean_nat_shiftr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_TrustedCore_nu2(lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_TrustedCore_collatz___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_TrustedCore_collatz(lean_object*);
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_TrustedCore_syracuseOdd___boxed(lean_object*);
lean_object* lean_nat_pow(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_mod(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_TrustedCore_syracuseOdd(lean_object*);
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_TrustedCore_syracuseIter(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_TrustedCore_collatz(lean_object* x_1) {
_start:
{
lean_object* x_2; lean_object* x_3; lean_object* x_4; uint8_t x_5; 
x_2 = lean_unsigned_to_nat(2u);
x_3 = lean_nat_mod(x_1, x_2);
x_4 = lean_unsigned_to_nat(0u);
x_5 = lean_nat_dec_eq(x_3, x_4);
lean_dec(x_3);
if (x_5 == 0)
{
lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; 
x_6 = lean_unsigned_to_nat(3u);
x_7 = lean_nat_mul(x_6, x_1);
x_8 = lean_unsigned_to_nat(1u);
x_9 = lean_nat_add(x_7, x_8);
lean_dec(x_7);
return x_9;
}
else
{
lean_object* x_10; lean_object* x_11; 
x_10 = lean_unsigned_to_nat(1u);
x_11 = lean_nat_shiftr(x_1, x_10);
return x_11;
}
}
}
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_TrustedCore_collatz___boxed(lean_object* x_1) {
_start:
{
lean_object* x_2; 
x_2 = lp_beale_x2dcollatz_BealeCollatz_TrustedCore_collatz(x_1);
lean_dec(x_1);
return x_2;
}
}
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_TrustedCore_collatzIter(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; uint8_t x_4; 
x_3 = lean_unsigned_to_nat(0u);
x_4 = lean_nat_dec_eq(x_1, x_3);
if (x_4 == 1)
{
lean_dec(x_1);
return x_2;
}
else
{
lean_object* x_5; lean_object* x_6; lean_object* x_7; 
x_5 = lean_unsigned_to_nat(1u);
x_6 = lean_nat_sub(x_1, x_5);
lean_dec(x_1);
x_7 = lp_beale_x2dcollatz_BealeCollatz_TrustedCore_collatz(x_2);
lean_dec(x_2);
x_1 = x_6;
x_2 = x_7;
goto _start;
}
}
}
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_TrustedCore_nu2(lean_object* x_1) {
_start:
{
lean_object* x_2; uint8_t x_3; 
x_2 = lean_unsigned_to_nat(0u);
x_3 = lean_nat_dec_eq(x_1, x_2);
if (x_3 == 0)
{
lean_object* x_4; lean_object* x_5; 
x_4 = lean_unsigned_to_nat(2u);
x_5 = lp_mathlib_Nat_maxPowDiv(x_4, x_1);
return x_5;
}
else
{
lean_dec(x_1);
return x_2;
}
}
}
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_TrustedCore_syracuseOdd(lean_object* x_1) {
_start:
{
lean_object* x_2; lean_object* x_3; lean_object* x_4; lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; 
x_2 = lean_unsigned_to_nat(3u);
x_3 = lean_nat_mul(x_2, x_1);
x_4 = lean_unsigned_to_nat(1u);
x_5 = lean_nat_add(x_3, x_4);
lean_dec(x_3);
x_6 = lean_unsigned_to_nat(2u);
lean_inc(x_5);
x_7 = lp_beale_x2dcollatz_BealeCollatz_TrustedCore_nu2(x_5);
x_8 = lean_nat_pow(x_6, x_7);
lean_dec(x_7);
x_9 = lean_nat_div(x_5, x_8);
lean_dec(x_8);
lean_dec(x_5);
return x_9;
}
}
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_TrustedCore_syracuseOdd___boxed(lean_object* x_1) {
_start:
{
lean_object* x_2; 
x_2 = lp_beale_x2dcollatz_BealeCollatz_TrustedCore_syracuseOdd(x_1);
lean_dec(x_1);
return x_2;
}
}
LEAN_EXPORT lean_object* lp_beale_x2dcollatz_BealeCollatz_TrustedCore_syracuseIter(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; uint8_t x_4; 
x_3 = lean_unsigned_to_nat(0u);
x_4 = lean_nat_dec_eq(x_1, x_3);
if (x_4 == 1)
{
lean_dec(x_1);
return x_2;
}
else
{
lean_object* x_5; lean_object* x_6; lean_object* x_7; 
x_5 = lean_unsigned_to_nat(1u);
x_6 = lean_nat_sub(x_1, x_5);
lean_dec(x_1);
x_7 = lp_beale_x2dcollatz_BealeCollatz_TrustedCore_syracuseOdd(x_2);
lean_dec(x_2);
x_1 = x_6;
x_2 = x_7;
goto _start;
}
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_mathlib_Mathlib_Data_Nat_Basic(uint8_t builtin);
lean_object* initialize_mathlib_Mathlib_NumberTheory_Padics_PadicVal_Basic(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_beale_x2dcollatz_BealeCollatz_TrustedCore(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_mathlib_Mathlib_Data_Nat_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_mathlib_Mathlib_NumberTheory_Padics_PadicVal_Basic(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
