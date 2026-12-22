/*
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Sofia Rodrigues
*/
#pragma once

namespace lean {
// A `std::unique_ptr` deleter calling `release`.
template<auto release> struct released_by { void operator()(auto * p) const { release(p); } };
}
