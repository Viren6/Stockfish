/*
  Stockfish, a UCI chess playing engine derived from Glaurung 2.1
  Copyright (C) 2004-2026 The Stockfish developers (see AUTHORS file)

  Stockfish is free software: you can redistribute it and/or modify
  it under the terms of the GNU General Public License as published by
  the Free Software Foundation, either version 3 of the License, or
  (at your option) any later version.

  Stockfish is distributed in the hope that it will be useful,
  but WITHOUT ANY WARRANTY; without even the implied warranty of
  MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
  GNU General Public License for more details.

  You should have received a copy of the GNU General Public License
  along with this program.  If not, see <http://www.gnu.org/licenses/>.
*/

#ifndef EVALUATE_H_INCLUDED
#define EVALUATE_H_INCLUDED

#include <string>

#include "misc.h"
#include "types.h"

namespace Stockfish {

class Position;

namespace Eval {

// The default net name MUST follow the format nn-[SHA256 first 12 digits].nnue
// for the build process (profile-build and fishtest) to work. Do not change the
// name of the macro or the location where this macro is defined, as it is used
// in the Makefile/Fishtest.
#define EvalFileDefaultName "nn-35415c76e052.nnue"

// The nets that several threads evaluate with for a part of the time. They were trained apart
// from the first one and from each other, so their mistakes are different ones.
#define EvalFileDefaultName2 "nn-b555ce35fff0.nnue"
#define EvalFileDefaultName3 "nn-664bedfa8ec3.nnue"
#define EvalFileDefaultName4 "nn-467bfbeb465e.nnue"
#define EvalFileDefaultName5 "nn-a729ba2eeb2a.nnue"
#define EvalFileDefaultName6 "nn-0d91de4de92f.nnue"
#define EvalFileDefaultName7 "nn-39cd24fd67e4.nnue"
#define EvalFileDefaultName8 "nn-87720b297dda.nnue"

constexpr int NetCount = 8;

// Whether so many threads use the other nets, too
constexpr bool uses_other_nets(usize threadCount) { return threadCount >= 4; }

// A search is cut into slices by the nodes of its main thread, and NetOfSlice names the net of
// sixteen of them in turn: 0 is the first one, 1 the second and so on. Nodes and not time, so a
// search of a given size uses the same nets on every computer and with every kind of limit. All
// threads change the net together, because two nets in one L3 cache push each other out. After a
// change the net has to come into the cache, which costs every thread about 0.2 ms. The turn
// begins with the search and shows all nets within its first eight slices, because many searches
// are short.
constexpr u64 NetSlice      = 65536;  // 0.1 s at 672,000 nodes a second, the speed of fishtest
constexpr int NetOfSlice[16] = {0, 1, 2, 3, 4, 5, 6, 7, 7, 6, 5, 4, 3, 2, 1, 0};

constexpr int net_at(u64 mainNodes) { return NetOfSlice[mainNodes / NetSlice % 16]; }

namespace NNUE {
class Network;
struct AccumulatorCaches;
class AccumulatorStack;
}

std::string trace(Position& pos, const Eval::NNUE::Network& network);

Value evaluate(const NNUE::Network&           network,
               const Position&                pos,
               Eval::NNUE::AccumulatorStack&  accumulators,
               Eval::NNUE::AccumulatorCaches& caches);
}  // namespace Eval

}  // namespace Stockfish

#endif  // #ifndef EVALUATE_H_INCLUDED
